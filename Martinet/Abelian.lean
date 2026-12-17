module

public import Mathlib.NumberTheory.NumberField.ClassNumber
import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.Core
import UnitDistance.Upstream.Yamaguchi.ClassFieldTheory.GlobalClassFieldTheory.Reciprocity.GlobalArtinCompatibility
import UnitDistance.Upstream.Yamaguchi.ValuedFieldTheory.Ramification.HilbertRamification.Dedekind.CompositumUnramified

/-!
# A degree bound for unramified abelian extensions

Over a totally complex number field all infinite Artin factors are trivial.
Trivial inertia at each finite prime makes the finite Artin factors trivial
on local units. Thus the surjective global Artin map descends through the
ordinary ideal class group.
-/

open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open scoped NumberField IsMulCommutative

namespace Martinet

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsTotallyComplex K]

private theorem integralAtFinitePlaces_le_artin_ker [IsAbelianGalois K L]
    (hI : ∀ P : Ideal (𝓞 L), P.IsMaximal → P.toAddSubgroup.inertia Gal(L/K) = ⊥) :
    IdeleGroup.integralAtFinitePlaces (K := K) ≤
      (globalArtinMonoidHom (K := K) (L := L)).ker := by
  intro a ha
  rw [MonoidHom.mem_ker, globalArtinMonoidHom_apply]
  refine (congrArg₂ (· * ·) ?_ ?_).trans (one_mul (1 : Gal(L/K)))
  · apply Finset.prod_eq_one
    intro v _
    have hw : (chosenInfinitePlaceAbove (L := L) v).IsUnramified K :=
      InfinitePlace.isUnramified_iff.mpr (.inr (IsTotallyComplex.isComplex _))
    unfold chosenInfinitePlaceArtinMonoidHom infinitePlaceArtinMonoidHomOfPlace
    rw [dite_eq_left hw]
    rfl
  · apply finprod_eq_one_of_forall_eq_one
    intro v
    apply chosenFinitePlaceArtinMonoidHom_eq_one_of_integral_of_unramifiedAt
    · change ∀ w : HeightOneSpectrum (𝓞 K), a.2 w ∈ (w.adicCompletionIntegers K).units at ha
      exact ha v
    · exact HilbertRamification.Dedekind.isUnramifiedAt_of_inertiaGroup_eq_bot
        (K := K) (M := L) _ (hI _ inferInstance)

variable [IsGalois K L]

/-- For an unramified abelian extension of a totally complex number field,
the ordinary ideal class group surjects onto the Galois group. -/
public theorem exists_classGroup_surjection_of_abelian_unramified
    (hcomm : ∀ a b : Gal(L/K), a * b = b * a)
    (hI : ∀ P : Ideal (𝓞 L), P.IsMaximal → P.toAddSubgroup.inertia Gal(L/K) = ⊥) :
    ∃ f : ClassGroup (𝓞 K) →* Gal(L/K), Function.Surjective f := by
  let : IsAbelianGalois K L := { is_comm.comm := hcomm }
  let A := globalArtinMonoidHom (K := K) (L := L)
  let N := IdeleGroup.integralAtFinitePlaces (K := K) ⊔ IdeleGroup.principalSubgroup K
  have hN : N ≤ A.ker := by
    apply sup_le (integralAtFinitePlaces_le_artin_ker K L hI)
    rintro _ ⟨x, rfl⟩
    exact globalArtinMonoidHom_principalIdele (K := K) (L := L) x
  let e := (IdeleGroup.quotientIntegralSupPrincipalEquiv (K := K)).symm
  refine ⟨(QuotientGroup.lift N A hN).comp e.toMonoidHom, ?_⟩
  exact (QuotientGroup.lift_surjective_of_surjective N A
    (globalArtinMonoidHom_surjective (K := K) (L := L)) hN).comp e.surjective

/-- The degree of the extension divides the ordinary class number. -/
public theorem finrank_dvd_classNumber_of_abelian_unramified
    (hcomm : ∀ a b : Gal(L/K), a * b = b * a)
    (hI : ∀ P : Ideal (𝓞 L), P.IsMaximal → P.toAddSubgroup.inertia Gal(L/K) = ⊥) :
    Module.finrank K L ∣ Nat.card (ClassGroup (𝓞 K)) := by
  obtain ⟨f, hf⟩ := exists_classGroup_surjection_of_abelian_unramified K L hcomm hI
  rw [← IsGalois.card_aut_eq_finrank K L]
  exact Subgroup.card_dvd_of_surjective f hf

/-- The ordinary class number bounds the degree of every unramified abelian
extension of a totally complex number field. -/
public theorem finrank_le_classNumber_of_abelian_unramified
    (hcomm : ∀ a b : Gal(L/K), a * b = b * a)
    (hI : ∀ P : Ideal (𝓞 L), P.IsMaximal → P.toAddSubgroup.inertia Gal(L/K) = ⊥) :
    Module.finrank K L ≤ Nat.card (ClassGroup (𝓞 K)) := by
  exact Nat.le_of_dvd Nat.card_pos
    (finrank_dvd_classNumber_of_abelian_unramified K L hcomm hI)

end Martinet
