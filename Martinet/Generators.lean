module

public import Martinet.RootInertia
public import Martinet.Generation

@[expose] public section

/-!
# Five inertia generators

Generation by all rational inertia implies that some inertia element
moves each radical. At such a prime the whole inertia group consists of
the identity and this single element. Taking one prime above each
ramified rational prime suffices for a finite 2-group.
-/

noncomputable section
open scoped NumberField Pointwise

namespace Martinet.Radicals

variable {M : Type} [Field M] [NumberField M] (R : Radicals M)

/-- A choice of an actual inertia automorphism moving each radical. -/
structure Generators where
  P : Fin 5 → Ideal (𝓞 M)
  x : Fin 5 → Gal(M/ℚ)
  maximal : ∀ i, (P i).IsMaximal
  mem : ∀ i, x i ∈ (P i).inertia Gal(M/ℚ)
  moves : ∀ i, x i (R.r i) ≠ R.r i

theorem exists_generators [IsGalois ℚ M] (c : Gal(M/ℚ)) (hc : ∀ i, c (R.r i) ≠ R.r i) :
    Nonempty R.Generators := by
  have ex : ∀ i, ∃ P : Ideal (𝓞 M), ∃ x : Gal(M/ℚ),
      P.IsMaximal ∧ x ∈ P.inertia Gal(M/ℚ) ∧ x (R.r i) ≠ R.r i := by
    intro i
    by_contra h
    have htop : MulAction.stabilizer Gal(M/ℚ) (R.r i) = ⊤ := by
      apply eq_top_of_contains_inertia M
      intro P hP σ hσ
      apply MulAction.mem_stabilizer_iff.mpr
      by_contra hmove
      exact h ⟨P, σ, hP, hσ, hmove⟩
    have hc' : c ∈ MulAction.stabilizer Gal(M/ℚ) (R.r i) := by rw [htop]; trivial
    exact hc i (MulAction.mem_stabilizer_iff.mp hc')
  choose P x hm hi hmove using ex
  exact ⟨P, x, hm, hi, hmove⟩

variable {R} (X : R.Generators)

namespace Generators

lemma ne_one (i : Fin 5) : X.x i ≠ 1 := by
  intro h
  apply X.moves i
  rw [h]
  rfl

lemma involution (i : Fin 5) : X.x i ^ 2 = 1 := by
  have := X.maximal i
  exact R.inertia_involution (X.mem i) (X.ne_one i)

lemma prime_mem (i : Fin 5) : (ramPrime i : 𝓞 M) ∈ X.P i :=
  R.prime_mem_of_moves (X.mem i) (X.moves i)

lemma fixes (i j : Fin 5) (hij : i ≠ j) : X.x i (R.r j) = R.r j := by
  have := X.maximal i
  exact R.fixes_other (X.prime_mem i) (X.mem i) hij

lemma sign (i j : Fin 5) : X.x j (R.r i) ≠ R.r i ↔ i = j := by
  constructor
  · intro h
    exact by_contra (fun hne => h (X.fixes j i (Ne.symm hne)))
  · rintro rfl
    exact X.moves i

lemma generate [IsGalois ℚ M] (h2 : IsPGroup 2 Gal(M/ℚ)) :
    Subgroup.closure (Set.range X.x) = ⊤ := by
  apply eq_top_of_contains_inertia_representatives M _ h2
  intro P hP
  by_cases ht : ∀ σ ∈ P.inertia Gal(M/ℚ), σ = 1
  · refine ⟨P, hP, rfl, fun σ hσ => ?_⟩
    rw [ht σ hσ]
    exact Subgroup.one_mem _
  obtain ⟨σ, hσ⟩ := not_forall.mp ht
  obtain ⟨hm, hn⟩ := not_imp.mp hσ
  obtain ⟨i, hi⟩ := not_forall.mp (mt (R.detects P hP σ hm) hn)
  have := X.maximal i
  have hover := R.liesOver_of_moves hm hi
  have hxover := R.liesOver_of_moves (X.mem i) (X.moves i)
  refine ⟨X.P i, X.maximal i, hxover.over.symm.trans hover.over, ?_⟩
  intro τ hτ
  by_cases h : τ = 1
  · rw [h]
    exact Subgroup.one_mem _
  rw [R.inertia_unique hτ (X.mem i) h (X.ne_one i)]
  exact Subgroup.subset_closure ⟨i, rfl⟩

end Generators
end Martinet.Radicals
