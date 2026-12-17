module

public import Martinet.TowerDerived
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

@[expose] public section

/-!
# From a uniform bound on derived length to a finite class tower

For every `n` there is a largest finite unramified Galois 2-extension of derived
length at most `n`. If this field is `E`, adjoining a layer of length at most
`n + 1` gives an abelian extension of `E`. Its degree over `E` is at most
the class number of `E`. Thus the next stage again has a largest member.

The arithmetic input is isolated in `AbelianDegreeBound`.
-/

noncomputable section

open IntermediateField Module NumberField
open scoped NumberField

namespace Martinet

/-- The class-number estimate used at each step, including over intermediate fields. -/
def AbelianDegreeBound : Prop :=
  ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] [IsTotallyComplex F] [IsGalois F L],
    (∀ σ τ : Gal(L/F), σ * τ = τ * σ) → FiniteUnramified F L →
    finrank F L ≤ Nat.card (ClassGroup (𝓞 F))

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K]
  {E L : IntermediateField K (AlgebraicClosure K)} {n : ℕ}

/-- A single class number bounds all degrees in the next stage. -/
theorem finrank_le_of_isGreatest_derivedTowerLayers (hAb : AbelianDegreeBound)
    (hE : IsGreatest (derivedTowerLayers K n) E)
    (hL : L ∈ derivedTowerLayers K (n + 1)) :
    finrank K L ≤ finrank K E * Nat.card (ClassGroup (𝓞 E)) := by
  let M := E ⊔ L
  have hM : M ∈ derivedTowerLayers K (n + 1) :=
    sup_mem_derivedTowerLayers (derivedTowerLayers_mono K (Nat.le_succ n) hE.1) hL
  have hEM : E ≤ M := le_sup_left
  let : Algebra E M := (inclusion hEM).toAlgebra
  have : FiniteDimensional K E := hE.1.1.1
  have : FiniteDimensional K M := hM.1.1
  have : NumberField E := NumberField.of_module_finite K E
  have : NumberField M := NumberField.of_module_finite K M
  have : IsTotallyComplex E := isTotallyComplex_of_algebra K E
  have : IsGalois K M := hM.1.2.1
  have : IsGalois E M := IsGalois.tower_top_of_isGalois K E M
  have hfix : fixedField (derivedSeries Gal(M/K) n) ≤
      (IsScalarTower.toAlgHom K E M).fieldRange := by
    change fixedField (derivedSeries Gal(M/K) n) ≤ restrict hEM
    intro x hx
    exact (mem_restrict hEM x).mpr
      (hE.2 (hM.1.derived_fixedField_mem n) ((mem_lift x).mpr hx))
  have hab := gal_comm_of_derived_fixedField_le hM.2 hfix
  calc
    finrank K L ≤ finrank K M := finrank_le_of_le_right (show L ≤ M from le_sup_right)
    _ = finrank K E * finrank E M := (finrank_mul_finrank K E M).symm
    _ ≤ finrank K E * Nat.card (ClassGroup (𝓞 E)) :=
      Nat.mul_le_mul_left _ (hAb E M hab hM.1.2.2.2.tower_top)

/-- Each finite bound on derived length cuts out a greatest finite layer. -/
theorem exists_isGreatest_derivedTowerLayers (hAb : AbelianDegreeBound) (n : ℕ) :
    ∃ E, IsGreatest (derivedTowerLayers K n) E := by
  induction n with
  | zero =>
    refine ⟨⊥, bot_mem_derivedTowerLayers K 0, ?_⟩
    intro L hL
    have : FiniteDimensional K L := hL.1.1
    have : IsGalois K L := hL.1.2.1
    have ht : (⊤ : Subgroup Gal(L/K)) = ⊥ := hL.2
    apply le_of_eq
    rw [← IntermediateField.finrank_eq_one_iff, ← IsGalois.card_aut_eq_finrank,
      ← Subgroup.card_top, ht, Subgroup.card_bot]
  | succ n ih =>
    obtain ⟨E, hE⟩ := ih
    exact exists_isGreatest_derivedTowerLayers_of_bounded
      (fun _ hL ↦ finrank_le_of_isGreatest_derivedTowerLayers hAb hE hL)

/-- Under a uniform derived length bound the full compositum is itself a layer. -/
theorem towerLayer_unramifiedTwoTower_of_derivedSeries_eq_bot (hAb : AbelianDegreeBound)
    (hd : ∀ L : IntermediateField K (AlgebraicClosure K), TowerLayer K L →
      derivedSeries Gal(L/K) n = ⊥) :
    TowerLayer K (unramifiedTwoTower K) := by
  obtain ⟨E, hE, hmax⟩ := exists_isGreatest_derivedTowerLayers (K := K) hAb n
  have heq : unramifiedTwoTower K = E :=
    le_antisymm (sSup_le fun L hL ↦ hmax ⟨hL, hd L hL⟩) (le_sSup hE.1)
  rw [heq]
  exact hE.1

/-- The tower is finite whenever every finite layer has the same derived length bound. -/
theorem finiteDimensional_unramifiedTwoTower_of_derivedSeries_eq_bot (hAb : AbelianDegreeBound)
    (hd : ∀ L : IntermediateField K (AlgebraicClosure K), TowerLayer K L →
      derivedSeries Gal(L/K) n = ⊥) :
    FiniteDimensional K (unramifiedTwoTower K) :=
  (towerLayer_unramifiedTwoTower_of_derivedSeries_eq_bot hAb hd).1

end Martinet
