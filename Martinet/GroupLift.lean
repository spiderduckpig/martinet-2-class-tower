module

public import Martinet.GroupSpan

@[expose] public section

/-!
# Surjective commutator maps on the lower central series

Surjectivity of both squaring and bracketing with a fixed involution on
one pair of consecutive layers forces the same on every subsequent pair.
In a nilpotent group one can then solve the commutator equation exactly.
-/

namespace Martinet.Circulant

open scoped commutatorElement

variable {G : Type*} [Group G] {n : ℕ} {u v c : G}
variable {ι : Type*} {x : ι → G}

theorem Involutions.next_square (hx : Involutions x) (hn : 1 ≤ n)
    (hs : Onto n (n + 1) (fun u : G => u ^ 2)) :
    Onto (n + 1) (n + 2) (fun u : G => u ^ 2) := by
  refine hx.span.step (spans_full G (n + 1)) (hx.square_map (Nat.le.step hn)).image ?_
  intro a _ y hy
  obtain ⟨v, hv, e⟩ := hs y hy
  exact ⟨⁅a, v⁆, bracket_mem _ hv, (bracket_congr_right a e).trans (bracket_square a hn hv)⟩

theorem Involutions.propagate (hx : Involutions x) (hn : 1 ≤ n)
    (hs : Onto n (n + 1) (fun u : G => u ^ 2))
    (hb : Onto n (n + 1) (fun u : G => ⁅c, u⁆)) :
    ∀ k, n ≤ k →
      Onto k (k + 1) (fun u : G => u ^ 2) ∧ Onto k (k + 1) (fun u : G => ⁅c, u⁆) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact ⟨hs, hb⟩
  | succ k hk ih =>
    have hpos := hn.trans hk
    have hnext := hx.next_square hpos ih.1
    refine ⟨hnext, ?_⟩
    intro u hu
    obtain ⟨v, hv, ev⟩ := hnext u hu
    obtain ⟨w, hw, ew⟩ := ih.2 v hv
    exact ⟨w ^ 2, hx.square_mem hw,
      ev.trans ((hx.square_congr ew).trans (bracket_square c hpos hw).symm)⟩

theorem lift_modulo
    (hb : ∀ k, n ≤ k → Onto k (k + 1) (fun u : G => ⁅c, u⁆))
    (hu : u ∈ L G (n + 1)) :
    ∀ k, n ≤ k → ∃ v ∈ L G n, q k u = q k ⁅c, v⁆ := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨1, (L G n).one_mem, by rw [commutatorElement_one_right, map_one, q_one.mpr hu]⟩
  | succ k hk ih =>
    obtain ⟨v, hv, ev⟩ := ih
    obtain ⟨d, hd, ed⟩ := q_eq_factor ev.symm
    obtain ⟨w, hw, ew⟩ := hb k hk d hd
    refine ⟨v * w, (L G n).mul_mem hv (L_anti hk hw), ?_⟩
    rw [← ed, map_mul, ew, bracket_mul_right _ _ hw]

theorem lift_exact (hG : Group.IsNilpotent G)
    (hb : ∀ k, n ≤ k → Onto k (k + 1) (fun u : G => ⁅c, u⁆))
    (hu : u ∈ L G (n + 1)) :
    ∃ v ∈ L G n, u = ⁅c, v⁆ := by
  obtain ⟨m, hm⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hG
  obtain ⟨v, hv, h⟩ := lift_modulo hb hu (n + m) (Nat.le_add_right n m)
  refine ⟨v, hv, inv_mul_eq_one.mp ?_⟩
  have h' : u⁻¹ * ⁅c, v⁆ ∈ L G m := L_anti (Nat.le.step (Nat.le_add_left m n)) (q_eq.mp h)
  change L G m = ⊥ at hm
  rwa [hm, Subgroup.mem_bot] at h'

/-- An involution conjugates each commutator with itself to its inverse. -/
theorem inverts_bracket (hc : c ^ 2 = 1) (u : G) :
    c * ⁅c, u⁆ * c⁻¹ = ⁅c, u⁆⁻¹ := by
  have h : ⁅c * c, u⁆ = 1 := by rw [← pow_two, hc, commutatorElement_one_left]
  rwa [commutatorElement_mul_left_eq_conj_mul, mul_eq_one_iff_eq_inv] at h

theorem Involutions.double_bracket (hx : Involutions x) (hc : c ^ 2 = 1)
    (hu : u ∈ L G n) :
    q (n + 2) ⁅c, ⁅c, u⁆⁆ = q (n + 2) (⁅c, u⁆ ^ 2) := by
  rw [commutatorElement_def c ⁅c, u⁆, inverts_bracket hc, ← pow_two, inv_pow, map_inv,
    hx.self_inv (hx.square_mem (bracket_mem c hu))]

/-- A group automorphism acting by inversion on a subgroup forces it to be abelian. -/
theorem commute_of_inverts (h : ∀ t ∈ L G n, MulAut.conj c t = t⁻¹)
    (hu : u ∈ L G n) (hv : v ∈ L G n) : Commute u v := by
  have ha := h _ ((L G n).mul_mem hu hv)
  rw [map_mul, h _ hu, h _ hv, ← mul_inv_rev] at ha
  exact (inv_injective ha).symm

theorem Involutions.abelian_tail (hx : Involutions x) (hG : Group.IsNilpotent G)
    (hc : c ^ 2 = 1) (hn : 1 ≤ n)
    (hs : Onto n (n + 1) (fun u : G => u ^ 2))
    (hb : Onto n (n + 1) (fun u : G => ⁅c, u⁆)) :
    ⁅L G (n + 1), L G (n + 1)⁆ = ⊥ := by
  have hi : ∀ t ∈ L G (n + 1), MulAut.conj c t = t⁻¹ := by
    intro t ht
    obtain ⟨v, _, rfl⟩ := lift_exact hG (fun k hk => (hx.propagate hn hs hb k hk).2) ht
    exact inverts_bracket hc v
  rw [eq_bot_iff, Subgroup.commutator_le]
  intro a ha b hb'
  exact Subgroup.mem_bot.mpr (commute_of_inverts hi ha hb').commutator_eq

theorem derived_of_abelian (h : ⁅L G 3, L G 3⁆ = ⊥) : derivedSeries G 3 = ⊥ := by
  have h₂ : derivedSeries G 2 ≤ L G 3 := bracket_L_one 1
  exact eq_bot_iff.mpr ((Subgroup.commutator_mono h₂ h₂).trans h.le)

end Martinet.Circulant
