module

public import Martinet.RootInertia
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

@[expose] public section

/-! # Complex conjugation on the five radicals -/

open NumberField
open scoped NumberField ComplexConjugate

namespace Martinet.Radicals

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M] (R : Radicals M)

/-- There is an involution over the rationals that moves all five radicals. -/
theorem conjugation :
    ∃ c : Gal(M/ℚ), c ^ 2 = 1 ∧ ∀ i, c (R.r i) ≠ R.r i := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (M →+* ℂ))
  obtain ⟨τ, hτ⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
    φ (ComplexEmbedding.conjugate φ) (Subsingleton.elim _ _)
  have hc : ComplexEmbedding.IsConj φ τ.symm := hτ.symm
  refine ⟨τ.symm, ?_, ?_⟩
  · rw [pow_two]
    exact AlgEquiv.ext (ComplexEmbedding.isConj_apply_apply hc)
  intro i hi
  have hconj : conj (φ (R.r i)) = φ (R.r i) := (hc.eq _).symm.trans (congrArg φ hi)
  obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.mp hconj
  have hsq := congrArg φ (R.sq i)
  rw [map_pow, hx, map_neg, map_natCast] at hsq
  have hx' : x^2 = -(ramPrime i : ℝ) := by exact_mod_cast hsq
  have hp : 0 < (ramPrime i : ℝ) := Nat.cast_pos.mpr (ramPrime_prime i).pos
  linarith [sq_nonneg x]

end Martinet.Radicals
