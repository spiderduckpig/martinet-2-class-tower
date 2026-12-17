module

public import Martinet.Generators
public import Martinet.RootFrobenius
public import Martinet.RootConjugation
public import Martinet.Group
public import Martinet.GroupSigns
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The absolute Galois calculation

The five quadratic signs detect the abelianization, so Frobenius and
complex conjugation have the required images in the finite group
criterion. The lift at each prime is adjusted by its own inertia
automorphism to make the diagonal sign positive.
-/

noncomputable section
open scoped NumberField

namespace Martinet
namespace Radicals

variable {M : Type} [Field M] [NumberField M] (R : Radicals M)

/-- Each sign is a character with values in the two-element group. -/
lemma sign_mul (i : Fin 5) (a b : Gal(M/ℚ)) :
    (a * b) (R.r i) ≠ R.r i ↔ ¬(a (R.r i) ≠ R.r i ↔ b (R.r i) ≠ R.r i) := by
  rw [AlgEquiv.mul_apply]
  have hn := (R.root_ne_neg i).symm
  rcases R.root_or_neg a i with ha | ha <;>
    rcases R.root_or_neg b i with hb | hb <;> simp [hb, ha, hn]

variable {R} (X : R.Generators)

namespace Generators

include X in
/-- Elements with equal signs have equal images modulo the commutator. -/
lemma commutator_of_same_signs [IsGalois ℚ M] (h2 : IsPGroup 2 Gal(M/ℚ))
    (a b : Gal(M/ℚ)) (hab : ∀ i, a (R.r i) ≠ R.r i ↔ b (R.r i) ≠ R.r i) :
    a⁻¹ * b ∈ commutator Gal(M/ℚ) := by
  classical
  let s : Fin 5 → Gal(M/ℚ) → Prop := fun i σ => σ (R.r i) ≠ R.r i
  have he := abelianization_signs X.x X.involution (X.generate h2) s
    (fun _ h => h rfl) R.sign_mul X.sign
  rw [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one, he a, he b]
  refine Finset.prod_congr rfl ?_
  intro i _
  have hi : s i a ↔ s i b := hab i
  simp only [hi]

/-- Choose the Frobenius lift with diagonal sign zero. -/
lemma frobenius [IsGalois ℚ M] (i : Fin 5) :
    ∃ f : Gal(M/ℚ), Commute (X.x i) f ∧
      ∀ j, f (R.r j) ≠ R.r j ↔ j = i + 1 ∨ j = i + 2 := by
  classical
  have := X.maximal i
  obtain ⟨σ, hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(M/ℚ) (X.P i)
  have hcomm := R.inertia_commute (X.mem i) (X.ne_one i) hσ.mem_stabilizer
  let f := if σ (R.r i) = R.r i then σ else σ * X.x i
  have hfix : f (R.r i) = R.r i := by
    unfold f
    split
    · assumption
    · next hn =>
      rw [AlgEquiv.mul_apply, (R.root_or_neg (X.x i) i).resolve_left (X.moves i), map_neg,
        (R.root_or_neg σ i).resolve_left hn, neg_neg]
  refine ⟨f, ?_, ?_⟩
  · unfold f
    split
    · exact hcomm
    · exact hcomm.mul_right (Commute.refl _)
  intro j
  by_cases hij : i = j
  · subst j
    simp [hfix]
  have he : f (R.r j) = σ (R.r j) := by
    unfold f
    split
    · rfl
    · rw [AlgEquiv.mul_apply, X.fixes i j hij]
  rw [he, R.frobenius_other hij (X.prime_mem i) hσ]
  unfold rowSign
  split <;> simp [*, (R.root_ne_neg j).symm]

private lemma row_xor : ∀ i j : Fin 5,
    (j = i + 1 ∨ j = i + 2) ↔ ¬ (j = i + 1 ↔ j = i + 2) := by
  decide +kernel

lemma frobenius_commutator [IsGalois ℚ M] (h2 : IsPGroup 2 Gal(M/ℚ))
    (i : Fin 5) (f : Gal(M/ℚ))
    (hf : ∀ j, f (R.r j) ≠ R.r j ↔ j = i + 1 ∨ j = i + 2) :
    f⁻¹ * (X.x (i+1) * X.x (i+2)) ∈ commutator Gal(M/ℚ) := by
  apply X.commutator_of_same_signs h2
  intro j
  rw [hf, R.sign_mul, X.sign, X.sign]
  exact row_xor i j

lemma conjugation_commutator [IsGalois ℚ M] (h2 : IsPGroup 2 Gal(M/ℚ))
    (c : Gal(M/ℚ)) (hc : ∀ j, c (R.r j) ≠ R.r j) :
    c⁻¹ * (X.x 0 * X.x 1 * X.x 2 * X.x 3 * X.x 4) ∈ commutator Gal(M/ℚ) := by
  apply X.commutator_of_same_signs h2
  intro j
  apply iff_of_true (hc j)
  simp only [R.sign_mul, X.sign]
  fin_cases j <;> decide

end Generators
end Radicals

/-- The five radicals and the inertia detection property force derived
length at most three in every such finite absolute group. -/
theorem absolute_bound : AbsoluteBound := by
  intro M _ _ _ h2 r hr hd
  let R : Radicals M := ⟨r, hr, hd⟩
  obtain ⟨c, hc, hcm⟩ := R.conjugation
  obtain ⟨X⟩ := R.exists_generators c hcm
  choose f hxf hf using X.frobenius
  exact circulant_derivedSeries_three h2 X.x f c X.involution (X.generate h2) hxf
    (fun i => X.frobenius_commutator h2 i (f i) (hf i)) hc
    (X.conjugation_commutator h2 c hcm)

end Martinet
