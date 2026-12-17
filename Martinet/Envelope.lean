module

public import Martinet.EnvelopeField
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# From the absolute bound to an arbitrary unramified layer

The product of the five radicals generates the quadratic base. An automorphism
fixing the radicals therefore restricts along every rational embedding of the
layer, by normality over the base. We apply this observation twice, to squares
of automorphisms for the exponent bound, and to inertia for unramifiedness.
-/

noncomputable section
open scoped NumberField

namespace Martinet
namespace Envelope

open IntermediateField NumberField

/-- The product check uses precisely the five primes in the absolute bound. -/
theorem prime_product :
    ramPrime 0 * ramPrime 1 * ramPrime 2 * ramPrime 3 * ramPrime 4 = 766227 := by
  decide +kernel

variable {K L M : Type} [Field K] [Field L] [Field M]
  [NumberField K] [NumberField L] [NumberField M]

omit [NumberField M] in
theorem radical_product_sq (r : Fin 5 → M) (hr : ∀ i, (r i)^2 = -(ramPrime i : M)) :
    (r 0 * r 1 * r 2 * r 3 * r 4)^2 = -766227 := by
  simp only [mul_pow, hr, neg_mul, mul_neg, neg_neg, ← Nat.cast_mul,
    prime_product, Nat.cast_ofNat]

private theorem not_rational {t : K} (ht : t^2 = -766227) :
    t ∉ (⊥ : IntermediateField ℚ K) := by
  rintro ⟨q, rfl⟩
  have hq : q^2 = (-766227 : ℚ) := by
    apply (algebraMap ℚ K).injective
    rw [map_pow, map_neg, map_ofNat]
    exact ht
  exact (not_lt_of_ge (sq_nonneg q)) (by rw [hq]; norm_num)

/-- An automorphism fixing the five radicals fixes every image of the base. -/
private theorem fix_base [Algebra.IsQuadraticExtension ℚ K] (hD : ∃ t : K, t^2 = -766227)
    (r : Fin 5 → M) (hr : ∀ i, (r i)^2 = -(ramPrime i : M))
    (σ : Gal(M/ℚ)) (hf : ∀ i, σ (r i) = r i) (j : K →ₐ[ℚ] M) :
    ∀ x, σ (j x) = j x := by
  obtain ⟨t, ht⟩ := hD
  let p := r 0 * r 1 * r 2 * r 3 * r 4
  have hp : σ p = p := by simp only [p, map_mul, hf]
  have hs : (j t)^2 = p^2 := by
    rw [← map_pow, ht, map_neg, map_ofNat]
    exact (radical_product_sq r hr).symm
  have hmem : t ∈ fixedAlong σ j := by
    rw [mem_fixedAlong]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
    · rw [h, hp]
    · rw [h, map_neg, hp]
  have hh := isSimpleOrder_of_finrank_prime ℚ K
    (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; exact Nat.prime_two)
  have htop : fixedAlong σ j = ⊤ := (hh.eq_bot_or_eq_top _).resolve_left
    (fun h => not_rational ht (h ▸ hmem))
  intro x
  rw [← mem_fixedAlong, htop]
  exact mem_top

variable [Algebra K L] [Algebra.IsQuadraticExtension ℚ K] [IsGalois K L]

/-- Restriction along an arbitrary rational embedding. We use the algebra
structure induced by this particular embedding when invoking normality. -/
private theorem restrict_along (hD : ∃ t : K, t^2 = -766227)
    (r : Fin 5 → M) (hr : ∀ i, (r i)^2 = -(ramPrime i : M))
    (σ : Gal(M/ℚ)) (hf : ∀ i, σ (r i) = r i) (j : L →ₐ[ℚ] M) :
    ∃ τ : Gal(L/K), Function.Semiconj j τ σ := by
  have hK := fix_base hD r hr σ hf (j.comp (IsScalarTower.toAlgHom ℚ K L))
  let : Algebra L M := j.toRingHom.toAlgebra
  let : Algebra K M := (j.toRingHom.comp (algebraMap K L)).toAlgebra
  let : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  let g : Gal(M/K) := { σ with commutes' := hK }
  exact ⟨g.restrictNormal L, g.restrictNormal_commutes L⟩

/-- The envelope has 2-power exponent. The same exponent bound works on
every conjugate because the relative Galois group is finite. -/
theorem isPGroup (hD : ∃ t : K, t^2 = -766227) (h2 : IsPGroup 2 Gal(L/K))
    (r : Fin 5 → M) (hr : ∀ i, (r i)^2 = -(ramPrime i : M))
    (hgen : Generated L r) : IsPGroup 2 Gal(M/ℚ) := by
  obtain ⟨k, hk⟩ := isPGroup_iff_exists_pow_pow_eq_one.mp h2
  refine isPGroup_iff_pow_pow_eq_one.mpr fun σ => ⟨k + 1, ?_⟩
  rw [pow_succ', pow_mul]
  have hfix : ∀ i, (σ^2) (r i) = r i := by
    intro i
    have he : (σ (r i))^2 = (r i)^2 := by rw [← map_pow, hr, map_neg, map_natCast]
    rw [sq, AlgEquiv.mul_apply]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · rw [h, h]
    · rw [h, map_neg, h, neg_neg]
  apply hgen
  · intro i
    rw [AlgEquiv.coe_pow]
    exact Function.iterate_fixed (hfix i) _
  intro j x
  obtain ⟨τ, hτ⟩ := restrict_along hD r hr (σ^2) hfix j
  have hi : Function.Semiconj j (τ ^ 2 ^ k : Gal(L/K)) ((σ^2) ^ 2 ^ k : Gal(M/ℚ)) := by
    rw [AlgEquiv.coe_pow τ, AlgEquiv.coe_pow (σ^2)]
    exact hτ.iterate_right _
  rw [hk τ] at hi
  exact (hi x).symm

omit [NumberField K] [Algebra.IsQuadraticExtension ℚ K] [IsGalois K L] in
/-- A restriction of an inertia element belongs to inertia at the contracted
prime. The unramified hypothesis for the original field kills it. -/
private theorem inertia_restriction (hu : FiniteUnramified K L)
    (P : Ideal (𝓞 M)) (hP : P.IsMaximal)
    (σ : Gal(M/ℚ)) (hσ : σ ∈ P.inertia Gal(M/ℚ))
    (j : L →ₐ[ℚ] M) (τ : Gal(L/K)) (hτ : Function.Semiconj j τ σ) : τ = 1 := by
  let : Algebra L M := j.toRingHom.toAlgebra
  have hQ : (P.under (𝓞 L)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
  have hin : τ ∈ (P.under (𝓞 L)).inertia Gal(L/K) := by
    apply Ideal.mem_inertia.mpr
    intro x
    change algebraMap (𝓞 L) (𝓞 M) (τ • x - x) ∈ P
    have he : algebraMap (𝓞 L) (𝓞 M) (τ • x) = σ • algebraMap (𝓞 L) (𝓞 M) x :=
      RingOfIntegers.ext (hτ (x : L))
    rw [map_sub, he]
    exact Ideal.mem_inertia.mp hσ _
  rw [hu _ hQ] at hin
  exact Subgroup.mem_bot.mp hin

/-- The five radicals detect every element of finite inertia in the envelope. -/
theorem inertia_eq_one (hD : ∃ t : K, t^2 = -766227) (hu : FiniteUnramified K L)
    (r : Fin 5 → M) (hr : ∀ i, (r i)^2 = -(ramPrime i : M))
    (hgen : Generated L r) (P : Ideal (𝓞 M)) (hP : P.IsMaximal)
    (σ : Gal(M/ℚ)) (hσ : σ ∈ P.inertia Gal(M/ℚ))
    (hf : ∀ i, σ (r i) = r i) : σ = 1 := by
  apply hgen σ hf
  intro j x
  obtain ⟨τ, hτ⟩ := restrict_along hD r hr σ hf j
  have h1 := inertia_restriction hu P hP σ hσ j τ hτ
  rw [h1] at hτ
  exact (hτ x).symm

omit [NumberField L] [Algebra.IsQuadraticExtension ℚ K] in
/-- Restriction to a subgroup and passage to a quotient preserve the
derived length bound. -/
theorem descend [Algebra L M] [IsGalois ℚ M] {n : ℕ}
    (h : derivedSeries Gal(M/ℚ) n = ⊥) : derivedSeries Gal(L/K) n = ⊥ := by
  let : Algebra K M := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  let : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  let : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
  have h' : derivedSeries Gal(M/K) n = ⊥ := by
    let f : Gal(M/K) →* Gal(M/ℚ) := AlgEquiv.restrictScalarsHom ℚ
    have hf : Function.Injective f := AlgEquiv.restrictScalarsHom_injective ℚ
    apply Subgroup.map_injective hf
    rw [Subgroup.map_bot]
    exact le_bot_iff.mp ((map_derivedSeries_le_derivedSeries f n).trans h.le)
  have hs := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M
  rw [← map_derivedSeries_eq hs n, h', Subgroup.map_bot]

end Envelope

/-- Every finite unramified Galois 2-extension of the quadratic field has
derived length at most three, given the finite absolute group bound. -/
theorem relative_bound (abs : AbsoluteBound) (K L : Type) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [Algebra.IsQuadraticExtension ℚ K]
    [IsGalois K L] (hD : ∃ t : K, t^2 = -766227)
    (h2 : IsPGroup 2 Gal(L/K)) (hu : FiniteUnramified K L) :
    derivedSeries Gal(L/K) 3 = ⊥ := by
  obtain ⟨M, _, _, _, _, r, hr, hgen⟩ := Envelope.exists_envelope L
  have hp := Envelope.isPGroup hD h2 r hr hgen
  have hi := Envelope.inertia_eq_one hD hu r hr hgen
  exact Envelope.descend (K := K) (L := L) (abs M hp r hr hi)

end Martinet
