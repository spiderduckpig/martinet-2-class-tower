module

public import Martinet.TowerLayer
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Finite layers of bounded derived length

Restriction embeds the Galois group of a compositum into the product of the two
factor groups. Hence a common derived length bound is preserved under composita.
When the degrees are bounded as well, a field of largest degree contains every
other field in the family.
-/

noncomputable section

open IntermediateField Module
open scoped commutatorElement

namespace Martinet

/-- The unramified Galois 2-extensions of derived length at most `n`. -/
def derivedTowerLayers (K : Type) [Field K] (n : ℕ) :
    Set (IntermediateField K (AlgebraicClosure K)) :=
  {L | TowerLayer K L ∧ derivedSeries Gal(L/K) n = ⊥}

private theorem map_eq_one_of_mem_derivedSeries {G H : Type} [Group G] [Group H]
    (f : G →* H) {n : ℕ} (hH : derivedSeries H n = ⊥) {g : G}
    (hg : g ∈ derivedSeries G n) : f g = 1 := by
  have hm := map_derivedSeries_le_derivedSeries f n (Subgroup.mem_map_of_mem f hg)
  rwa [hH, Subgroup.mem_bot] at hm

/-- If the fixed field of the nth derived subgroup is contained in `E`, then
`Gal(L/E)` is abelian as soon as the next derived subgroup is trivial. -/
theorem gal_comm_of_derived_fixedField_le {K E L : Type} [Field K] [Field E] [Field L]
    [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [FiniteDimensional K L] {n : ℕ}
    (hd : derivedSeries Gal(L/K) (n + 1) = ⊥)
    (hE : fixedField (derivedSeries Gal(L/K) n) ≤ (IsScalarTower.toAlgHom K E L).fieldRange)
    (σ τ : Gal(L/E)) : σ * τ = τ * σ := by
  have hmem (ρ : Gal(L/E)) : ρ.restrictScalars K ∈ derivedSeries Gal(L/K) n := by
    rw [← fixingSubgroup_fixedField (derivedSeries Gal(L/K) n),
      IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    obtain ⟨y, rfl⟩ := hE hx
    exact ρ.commutes y
  have hc : ⁅σ.restrictScalars K, τ.restrictScalars K⁆ ∈ derivedSeries Gal(L/K) (n + 1) :=
    Subgroup.commutator_mem_commutator (hmem σ) (hmem τ)
  rw [hd, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hc
  exact AlgEquiv.restrictScalars_injective K hc

variable {K : Type} [Field K] {E L : IntermediateField K (AlgebraicClosure K)} {n : ℕ}

/-- The trivial extension belongs to every stage. -/
theorem bot_mem_derivedTowerLayers (K : Type) [Field K] (n : ℕ) :
    ⊥ ∈ derivedTowerLayers K n := by
  let F : IntermediateField K (AlgebraicClosure K) := ⊥
  have hcard : Nat.card Gal(F/K) = 1 := by
    rw [IsGalois.card_aut_eq_finrank]
    exact IntermediateField.finrank_bot
  have : Subsingleton Gal(F/K) := (Nat.card_eq_one_iff_unique.mp hcard).1
  have : Subsingleton (Subgroup Gal(F/K)) := Subgroup.subsingleton_iff.mpr inferInstance
  change TowerLayer K F ∧ derivedSeries Gal(F/K) n = ⊥
  exact ⟨⟨inferInstance, inferInstance, IsPGroup.of_subsingleton 2 _,
    fun _ _ ↦ Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩

theorem derivedTowerLayers_mono (K : Type) [Field K] : Monotone (derivedTowerLayers K) := by
  intro n m hnm L hL
  exact ⟨hL.1, eq_bot_iff.mpr ((derivedSeries_antitone _ hnm).trans hL.2.le)⟩

variable [NumberField K]

/-- Taking a compositum preserves a common derived length bound. -/
theorem sup_mem_derivedTowerLayers (hE : E ∈ derivedTowerLayers K n)
    (hL : L ∈ derivedTowerLayers K n) : E ⊔ L ∈ derivedTowerLayers K n := by
  have : IsGalois K E := hE.1.2.1
  have : IsGalois K L := hL.1.2.1
  refine ⟨hE.1.sup hL.1, eq_bot_iff.mpr ?_⟩
  intro σ hσ
  apply Subgroup.mem_bot.mpr
  let f := restrictNormalHomSupProd E L
  apply restrictNormalHomSupProd_injective E L
  rw [map_one]
  exact Prod.ext
    (map_eq_one_of_mem_derivedSeries ((MonoidHom.fst _ _).comp f) hE.2 hσ)
    (map_eq_one_of_mem_derivedSeries ((MonoidHom.snd _ _).comp f) hL.2 hσ)

/-- The fixed field of the nth derived subgroup in a layer, viewed inside the
original algebraic closure, is a layer of derived length at most `n`. -/
theorem TowerLayer.derived_fixedField_mem (hL : TowerLayer K L) (n : ℕ) :
    lift (fixedField (derivedSeries Gal(L/K) n)) ∈ derivedTowerLayers K n := by
  have : FiniteDimensional K L := hL.1
  have : IsGalois K L := hL.2.1
  let A := fixedField (derivedSeries Gal(L/K) n)
  let F := lift A
  have hFL : F ≤ L := lift_le A
  have : IsGalois K F := IsGalois.of_algEquiv (liftAlgEquiv A)
  refine ⟨hL.of_le hFL, ?_⟩
  let : Algebra F L := (inclusion hFL).toAlgebra
  have hr : Function.Surjective (AlgEquiv.restrictNormalHom F : Gal(L/K) →* Gal(F/K)) :=
    AlgEquiv.restrictNormalHom_surjective L
  rw [← map_derivedSeries_eq hr, Subgroup.map_eq_bot_iff, AlgEquiv.ker_restrictNormalHom]
  change derivedSeries Gal(L/K) n ≤ (restrict hFL).fixingSubgroup
  exact (IntermediateField.le_iff_le _ _).mp (lift_injective L (lift_restrict hFL)).le

/-- Bounded degrees give a greatest layer, since adjoining any other layer to
one of maximal degree cannot increase its degree. -/
theorem exists_isGreatest_derivedTowerLayers_of_bounded {b : ℕ}
    (hb : ∀ L ∈ derivedTowerLayers K n, finrank K L ≤ b) :
    ∃ E, IsGreatest (derivedTowerLayers K n) E := by
  let s : Set ℕ := (fun L : IntermediateField K (AlgebraicClosure K) ↦ finrank K L) ''
    derivedTowerLayers K n
  have hne : s.Nonempty := ⟨_, ⊥, bot_mem_derivedTowerLayers K n, rfl⟩
  have hs : BddAbove s := by
    refine ⟨b, ?_⟩
    rintro _ ⟨L, hL, rfl⟩
    exact hb L hL
  obtain ⟨E, hE, he⟩ := Nat.sSup_mem hne hs
  refine ⟨E, hE, ?_⟩
  intro L hL
  have hEL := sup_mem_derivedTowerLayers hE hL
  have : FiniteDimensional K ↥(E ⊔ L) := hEL.1.1
  have hdeg : finrank K ↥(E ⊔ L) ≤ finrank K E :=
    (le_csSup hs ⟨E ⊔ L, hEL, rfl⟩).trans he.ge
  exact le_sup_right.trans (eq_of_le_of_finrank_le le_sup_left hdeg).ge

end Martinet
