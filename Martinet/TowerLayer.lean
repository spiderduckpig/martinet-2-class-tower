module

public import Martinet.Basic
public import Mathlib.FieldTheory.Galois.IsGaloisGroup
public import Mathlib.RingTheory.Invariant.Basic

@[expose] public section

/-! # Unramified subextensions and composita of tower layers -/

noncomputable section

open NumberField IntermediateField
open scoped NumberField

namespace Martinet

section Inertia

variable {K E L : Type} [Field K] [Field E] [Field L]
  [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]

/-- Raising the base field preserves trivial inertia. -/
theorem FiniteUnramified.tower_top (h : FiniteUnramified K L) : FiniteUnramified E L := by
  intro P hP
  apply eq_bot_iff.mpr
  intro σ hσ
  have hmem : σ.restrictScalars K ∈ P.inertia Gal(L/K) := hσ
  rw [h P hP, Subgroup.mem_bot] at hmem
  exact Subgroup.mem_bot.mpr (AlgEquiv.restrictScalars_injective K hmem)

variable [NumberField K] [NumberField E] [NumberField L] [IsGalois K L] [Normal K E]

/-- In a finite Galois tower, restriction maps inertia onto the inertia group below. -/
theorem map_inertia_restrictNormalHom (p : Ideal (𝓞 E)) (P : Ideal (𝓞 L))
    [P.LiesOver p] [P.IsPrime] :
    (P.inertia Gal(L/K)).map (AlgEquiv.restrictNormalHom E) = p.inertia Gal(E/K) := by
  let H := _root_.fixingSubgroup Gal(L/K) (Set.range (algebraMap E L))
  have : IsGaloisGroup H E L := IsGaloisGroup.of_isScalarTower Gal(L/K) K L E
  have hGI : IsGaloisGroup H (𝓞 E) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing H (𝓞 E) (𝓞 L) E L
  have : Algebra.IsInvariant (𝓞 E) (𝓞 L) H := hGI.isInvariant
  refine Ideal.map_inertia_of_surjective (AlgEquiv.restrictNormalHom E) H p P
    (AlgEquiv.restrictNormalHom_surjective L) ?_ ?_
  · rw [AlgEquiv.ker_restrictNormalHom]
    exact le_rfl
  · intro σ x
    apply RingOfIntegers.coe_injective
    exact AlgEquiv.restrictNormal_commutes σ E x.1

/-- Unramifiedness descends to normal subextensions. -/
theorem FiniteUnramified.tower_bot (h : FiniteUnramified K L) : FiniteUnramified K E := by
  intro p hp
  obtain ⟨P, hP, hover⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  rw [← map_inertia_restrictNormalHom (K := K) p P, h P hP, Subgroup.map_bot]

/-- An inertia element restricts trivially on an unramified normal subextension. -/
theorem FiniteUnramified.restrict_eq_one (h : FiniteUnramified K E)
    {P : Ideal (𝓞 L)} [P.IsMaximal] {σ : Gal(L/K)} (hσ : σ ∈ P.inertia Gal(L/K)) :
    AlgEquiv.restrictNormalHom E σ = 1 := by
  have hm := Subgroup.mem_map_of_mem (AlgEquiv.restrictNormalHom E) hσ
  rw [map_inertia_restrictNormalHom (P.under (𝓞 E)) P,
    h _ (Ideal.isMaximal_under_of_isIntegral_of_isMaximal P), Subgroup.mem_bot] at hm
  exact hm

end Inertia

private theorem isPGroup_two_prod {G H : Type} [Group G] [Group H] [Finite G] [Finite H]
    (hG : IsPGroup 2 G) (hH : IsPGroup 2 H) : IsPGroup 2 (G × H) := by
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp hG
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp hH
  exact IsPGroup.of_card (n := a + b) (by rw [Nat.card_prod, ha, hb, pow_add])

section Layers

variable {K : Type} [Field K] [NumberField K]
  {E L : IntermediateField K (AlgebraicClosure K)}

/-- The compositum of two layers is again a layer. Its automorphisms are determined
by restriction to the two factors, so inertia vanishes if it does on both. -/
theorem TowerLayer.sup (hE : TowerLayer K E) (hL : TowerLayer K L) :
    TowerLayer K (E ⊔ L) := by
  obtain ⟨hEf, hEg, hEp, hEu⟩ := hE
  obtain ⟨hLf, hLg, hLp, hLu⟩ := hL
  have : IsGalois K ↥(E ⊔ L) := ⟨⟩
  refine ⟨inferInstance, inferInstance, (isPGroup_two_prod hEp hLp).of_injective _
    (restrictNormalHomSupProd_injective E L), ?_⟩
  have : NumberField E := NumberField.of_module_finite K E
  have : NumberField L := NumberField.of_module_finite K L
  have : NumberField ↥(E ⊔ L) := NumberField.of_module_finite K _
  let : Algebra E ↥(E ⊔ L) := (inclusion le_sup_left).toAlgebra
  let : Algebra L ↥(E ⊔ L) := (inclusion le_sup_right).toAlgebra
  intro P hP
  apply eq_bot_iff.mpr
  intro σ hσ
  apply Subgroup.mem_bot.mpr
  apply restrictNormalHomSupProd_injective E L
  rw [map_one]
  exact Prod.ext (hEu.restrict_eq_one hσ) (hLu.restrict_eq_one hσ)

/-- Normal subextensions of a layer are layers. -/
theorem TowerLayer.of_le (hL : TowerLayer K L) (h : E ≤ L) [IsGalois K E] :
    TowerLayer K E := by
  obtain ⟨hLf, hLg, hLp, hLu⟩ := hL
  let : Algebra E L := (inclusion h).toAlgebra
  have : NumberField L := NumberField.of_module_finite K L
  have : NumberField E := NumberField.of_tower K L E
  exact ⟨inferInstance, inferInstance,
    hLp.of_surjective (AlgEquiv.restrictNormalHom E) (AlgEquiv.restrictNormalHom_surjective L),
    hLu.tower_bot⟩

end Layers

end Martinet
