module

public import Martinet.TowerBound
public import Martinet.Abelian

@[expose] public section

/-! # Finiteness of the full unramified 2-tower from derived length three -/

noncomputable section

namespace Martinet

/-- The class-number input holds over every totally complex number field. -/
theorem abelianDegreeBound : AbelianDegreeBound := by
  intro F L _ _ _ _ _ _ _ hcomm hI
  exact finrank_le_classNumber_of_abelian_unramified F L hcomm hI

/-- A uniform derived length bound of three on the finite layers forces the
full unramified 2-tower of a totally complex number field to be finite. -/
theorem finiteDimensional_unramifiedTwoTower (K : Type) [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K]
    (h : ∀ L : IntermediateField K (AlgebraicClosure K), TowerLayer K L →
      derivedSeries Gal(L/K) 3 = ⊥) :
    FiniteDimensional K (unramifiedTwoTower K) :=
  finiteDimensional_unramifiedTwoTower_of_derivedSeries_eq_bot abelianDegreeBound h

end Martinet
