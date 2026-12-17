module

public import Martinet.Rank
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.FieldTheory.Finiteness

@[expose] public section

/-!
# The dimension of the class group modulo squares
-/

open NumberField

namespace Martinet

/-- The class group modulo squares, written additively. -/
abbrev ClassGroupModSquares (K : Type) [Field K] [NumberField K] :=
  Additive (ClassGroup (𝓞 K) ⧸ (powMonoidHom (α := ClassGroup (𝓞 K)) 2).range)

/-- The quotient carries its natural vector space structure over the field of two elements. -/
noncomputable scoped instance classGroupModSquaresModule (K : Type) [Field K] [NumberField K] :
    Module (ZMod 2) (ClassGroupModSquares K) :=
  AddCommGroup.zmodModule (n := 2) fun x => by
    change x.toMul ^ 2 = 1
    refine QuotientGroup.induction_on x.toMul (fun a => ?_)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨a,rfl⟩

variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]

/-- The ideal class 2-rank of the quadratic field of discriminant -766227 is four. -/
theorem classGroup_twoRank_eq_four (hD : ∃ t : K, t^2 = -766227) :
    Module.finrank (ZMod 2) (ClassGroupModSquares K) = 4 := by
  have h : Nat.card (ClassGroupModSquares K) = 16 := card_classGroup_mod_squares hD
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2),
    Nat.card_eq_fintype_card, ZMod.card] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 2) (h.trans (by decide))

end Martinet
