module

public import Mathlib.NumberTheory.NumberField.ExistsRamified
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Nilpotent

/-!
# Generation by inertia over the rationals

If a subgroup contains all the finite inertia groups, the ramification
indices above its fixed field already account for the full ramification
over the rationals. The fixed field therefore has no ramified prime.
-/

open scoped NumberField Pointwise
open IntermediateField

namespace Martinet

variable (M : Type) [Field M] [NumberField M] [IsGalois ℚ M] (H : Subgroup Gal(M/ℚ))

/-- An inertia group contained in `H` gives an unramified prime in the fixed field. -/
public theorem isUnramifiedAt_int_fixedField_of_inertia_le
    (Q : Ideal (𝓞 (fixedField H))) [Q.IsMaximal]
    (P : Ideal (𝓞 M)) [P.IsMaximal] [P.LiesOver Q]
    (hP : P.inertia Gal(M/ℚ) ≤ H) :
    Algebra.IsUnramifiedAt ℤ Q := by
  have : IsGaloisGroup H (fixedField H) M := IsGaloisGroup.subgroup Gal(M/ℚ) ℚ M H
  have : IsGaloisGroup H (𝓞 (fixedField H)) (𝓞 M) :=
    IsGaloisGroup.of_isFractionRing H (𝓞 (fixedField H)) (𝓞 M) (fixedField H) M
  have he : P.ramificationIdx ℤ = P.ramificationIdx (𝓞 (fixedField H)) := by
    calc
      P.ramificationIdx ℤ = Nat.card (P.inertia Gal(M/ℚ)) := by
        rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(M/ℚ)) (P.under ℤ) P,
          Ideal.ramificationIdxIn_eq_ramificationIdx (P.under ℤ) P Gal(M/ℚ)]
      _ = Nat.card (P.inertia H) :=
        (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hP).toEquiv).symm
      _ = P.ramificationIdx (𝓞 (fixedField H)) := by
        rw [Ideal.card_inertia_eq_ramificationIdxIn (G := H) Q P,
          Ideal.ramificationIdxIn_eq_ramificationIdx Q P H]
  apply Ideal.ramificationIdx_eq_one_iff.mp
  have ht := Ideal.ramificationIdx_tower (R := ℤ) Q P
  rw [← he, right_eq_mul₀ (P.ramificationIdx_pos ℤ).ne'] at ht
  exact ht

/-- The inertia groups at all finite primes of a Galois number field generate
the full Galois group over `ℚ`. No normality hypothesis on `H` is needed. -/
public theorem eq_top_of_contains_inertia
    (h : ∀ P : Ideal (𝓞 M), P.IsMaximal → P.inertia Gal(M/ℚ) ≤ H) :
    H = ⊤ := by
  have hF : fixedField H = ⊥ := by
    apply IntermediateField.finrank_eq_one_iff.mp
    by_contra hne
    obtain ⟨Q, hQ, hram⟩ :=
      NumberField.exists_not_isUnramifiedAt_int (𝒪 := 𝓞 (fixedField H)) hne
    obtain ⟨P, hP, hover⟩ :=
      Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) Q
    exact hram (isUnramifiedAt_int_fixedField_of_inertia_le M H Q P (h P hP))
  rw [← fixingSubgroup_fixedField H, hF, fixingSubgroup_bot]

/-- For a finite Galois 2-extension over `ℚ`, one inertia group over each
rational prime suffices. Any maximal proper subgroup would be normal, and
thus contain all conjugates of the chosen groups. -/
public theorem eq_top_of_contains_inertia_representatives
    (h2 : IsPGroup 2 Gal(M/ℚ))
    (h : ∀ P : Ideal (𝓞 M), P.IsMaximal → ∃ Q : Ideal (𝓞 M),
      Q.IsMaximal ∧ Q.under ℤ = P.under ℤ ∧ Q.inertia Gal(M/ℚ) ≤ H) :
    H = ⊤ := by
  by_contra hproper
  obtain ⟨J, hJ, hHJ⟩ := (eq_top_or_exists_le_coatom H).resolve_left hproper
  have : Group.IsNilpotent Gal(M/ℚ) := h2.isNilpotent
  have hn : J.Normal := Subgroup.NormalizerCondition.normal_of_coatom J
    Group.normalizerCondition_of_isNilpotent hJ
  apply hJ.1
  apply eq_top_of_contains_inertia M J
  intro P hP
  obtain ⟨Q, hQ, he, hI⟩ := h P hP
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 M) Gal(M/ℚ) Q P he
  rw [hg, Ideal.inertia_smul]
  rintro _ ⟨σ, hσ, rfl⟩
  exact hn.conj_mem σ (hHJ (hI hσ)) g

end Martinet
