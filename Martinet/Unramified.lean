module

public import Martinet.Basic
public import Mathlib.NumberTheory.NumberField.ExistsRamified

@[expose] public section

/-! # The ordinary unramifiedness condition on rings of integers -/

open scoped NumberField

namespace Martinet

/-- For Galois extensions of number fields the condition used in the
finite-layer calculations is equivalent to algebraic unramifiedness at
every maximal ideal of the ring of integers. -/
theorem finiteUnramified_iff (K L : Type) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsGalois K L] :
    FiniteUnramified K L ↔ ∀ (P : Ideal (𝓞 L)) (_ : P.IsMaximal), Algebra.IsUnramifiedAt (𝓞 K) P := by
  unfold FiniteUnramified
  refine forall_congr' fun P => forall_congr' fun hP => ?_
  rw [← Subgroup.card_eq_one, Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K))
      (P.under (𝓞 K)) P, Ideal.ramificationIdxIn_eq_ramificationIdx _ P Gal(L/K),
    Ideal.ramificationIdx_eq_one_iff]

end Martinet
