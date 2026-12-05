module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marthe Bonamy, Cyril Gavoille, Timothé
   Picavet, Alexandra Wesolek, "Distributed Approximation Algorithms for Minimum Dominating Set
   in Locally Nice Graphs", arXiv:2507.04960, https://arxiv.org/abs/2507.04960. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04960.EulerGenus

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators

/-!
# Minor Closure of Bounded Euler Genus

This module proves dual face-merging under edge deletion (`flagDeleteEdge_face_merge`), single-edge
contraction closure (`HasEulerGenusLe.contractEdge`), and full graph-minor closure
(`HasEulerGenusLe.of_minor`) for `HasEulerGenusLe`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_04960

open SimpleGraph CombinatorialMap

universe u

/-! ### 3. Dual Face-Merge, Single-Edge Contraction, and Full Minor Closure -/

section MinorClosure

/-- On a finite type, `SameCycle` is witnessed by a natural power. -/
private theorem perm_sameCycle_iff_nat {α : Type*} [Finite α] {f : Equiv.Perm α} {x y : α} :
    f.SameCycle x y ↔ ∃ n : ℕ, (f ^ n) x = y := by
  constructor
  · rintro ⟨k, rfl⟩
    have hpos : 0 < orderOf f := (isOfFinOrder_of_finite f).orderOf_pos
    let r : ℕ := (k % (orderOf f : ℤ)).toNat
    refine ⟨r, ?_⟩
    have hr : (r : ℤ) = k % (orderOf f : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k (by exact_mod_cast hpos.ne'))
    rw [← zpow_natCast, hr, zpow_mod_orderOf]
  · rintro ⟨n, rfl⟩
    exact ⟨(n : ℤ), by simp⟩

/-- **Face-merge theorem under edge deletion**: when an edge `e = M.edgeOf x` separates two
distinct faces `f₁ = M.faceOf x ≠ f₂ = M.faceOf (M.τ₂ x)`, deleting `e` leaves all faces outside
`{f₁, f₂}` unchanged and merges all surviving flags of `f₁ ∪ f₂` into a single face! -/
theorem flagDeleteEdge_face_merge (M : FlagMap.{u}) (x : M.Fl)
    (hf12 : M.faceOf x ≠ M.faceOf (M.τ₂ x)) :
    let e := M.edgeOf x
    let M' := flagDeleteEdge M e
    let Uold : Set M.Face := {M.faceOf x, M.faceOf (M.τ₂ x)}
    (∀ y₁ y₂ : M'.Fl, M.faceOf y₁.1 ∉ Uold →
      (M'.faceOf y₁ = M'.faceOf y₂ ↔ M.faceOf y₁.1 = M.faceOf y₂.1)) ∧
    (∀ y₁ y₂ : M'.Fl, M.faceOf y₁.1 ∈ Uold → M.faceOf y₂.1 ∈ Uold →
      M'.faceOf y₁ = M'.faceOf y₂) := by
  classical
  set e := M.edgeOf x
  set M' := flagDeleteEdge M e
  set f₁ := M.faceOf x
  set f₂ := M.faceOf (M.τ₂ x)
  let Uold : Set M.Face := {f₁, f₂}
  -- Part 1: faces outside `Uold` are untouched by `flagDeleteEdge`.
  have hnot_old_edge : ∀ y : M.Fl, M.faceOf y ∉ Uold → M.edgeOf y ≠ e := by
    intro y hy he
    rcases M.edgeOf_eq_edgeOf_iff.mp he.symm with rfl | rfl | rfl | rfl
    · exact hy (Or.inl rfl)
    · exact hy (Or.inl (M.faceOf_τ₀ x))
    · exact hy (Or.inr rfl)
    · exact hy (Or.inr (M.faceOf_τ₀ (M.τ₂ x)))
  have hnot_old_facePerm : ∀ y : M'.Fl, M.faceOf y.1 ∉ Uold →
      (M'.facePerm y).1 = M.facePerm y.1 := by
    intro y hy
    change deleteTau1Fun M e (M.τ₀ y.1) = M.τ₁ (M.τ₀ y.1)
    exact deleteTau1Fun_of_ne M e (hnot_old_edge _ (by rwa [M.faceOf_τ₁, M.faceOf_τ₀]))
  have hnot_old_sameCycle : ∀ y₁ y₂ : M'.Fl, M.faceOf y₁.1 ∉ Uold →
      (M'.facePerm.SameCycle y₁ y₂ ↔ M.facePerm.SameCycle y₁.1 y₂.1) := by
    intro y₁ y₂ hy₁
    have hpow : ∀ n : ℕ, ((M'.facePerm ^ n) y₁).1 = (M.facePerm ^ n) y₁.1 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
        have hcur : M.faceOf ((M'.facePerm ^ n) y₁).1 ∉ Uold := by
          rw [ih]
          have : M.faceOf ((M.facePerm ^ n) y₁.1) = M.faceOf y₁.1 :=
            M.faceOf_eq_faceOf_iff.mpr (Or.inl ⟨-(n : ℤ), by simp⟩)
          rwa [this]
        rw [hnot_old_facePerm _ hcur, ih]
    constructor
    · intro h; obtain ⟨n, hn⟩ := perm_sameCycle_iff_nat.mp h
      exact ⟨(n : ℤ), by rw [zpow_natCast, ← hpow n, hn]⟩
    · intro h; obtain ⟨n, hn⟩ := perm_sameCycle_iff_nat.mp h
      exact ⟨(n : ℤ), Subtype.ext (by rw [zpow_natCast, hpow n, hn])⟩
  have hpart1 : ∀ y₁ y₂ : M'.Fl, M.faceOf y₁.1 ∉ Uold →
      (M'.faceOf y₁ = M'.faceOf y₂ ↔ M.faceOf y₁.1 = M.faceOf y₂.1) := by
    intro y₁ y₂ hy₁
    rw [M'.faceOf_eq_faceOf_iff, M.faceOf_eq_faceOf_iff, hnot_old_sameCycle y₁ y₂ hy₁,
      hnot_old_sameCycle (M'.τ₀ y₁) y₂ (by
        change M.faceOf (M.τ₀ y₁.1) ∉ Uold; rwa [M.faceOf_τ₀])]
    rfl
  -- Part 2: every surviving flag on `f₁` lies in the same `M'`-face as `M.facePerm x` (if `f₁` has
  -- any surviving flag), and every surviving flag on `f₂` lies in the same `M'`-face as
  -- `M.facePerm (M.τ₂ x)`, and when BOTH exist, `M'.facePerm` links them!
  have hon_face_chain : ∀ (a : M.Fl), M.edgeOf a = e →
      (∀ w : M.Fl, M.faceOf w = M.faceOf a → w ≠ a → w ≠ M.τ₀ a → M.edgeOf w ≠ e) →
      ∀ y : M'.Fl, M.faceOf y.1 = M.faceOf a →
        ∃ (ha1 : M.edgeOf (M.facePerm a) ≠ e), M'.faceOf y = M'.faceOf ⟨M.facePerm a, ha1⟩ := by
    intro a hae havoid y hyf
    -- Walk `M.facePerm` along `M.faceOf a`: since `y` is on `M.faceOf a` and `y ∉ e`,
    -- either `y` or `M'.τ₀ y` is in the `M.facePerm`-cycle of `a`!
    set d := Function.minimalPeriod M.facePerm a
    have hd_pos : 0 < d := by
      change 0 < Function.minimalPeriod M.facePerm a
      rw [← M.faceDegree_faceOf_eq_minimalPeriod]; exact M.faceDegree_pos _
    have hex_k : ∀ z : M'.Fl, M.facePerm.SameCycle a z.1 →
        ∃ k : ℕ, 1 ≤ k ∧ k < d ∧ (M.facePerm ^ k) a = z.1 := by
      intro z hsc
      obtain ⟨n, hn⟩ := perm_sameCycle_iff_nat.mp hsc
      have hmod_eq : (M.facePerm ^ (n % d)) a = (M.facePerm ^ n) a := by
        rw [Equiv.Perm.coe_pow, Equiv.Perm.coe_pow]
        exact Function.iterate_mod_minimalPeriod_eq (f := M.facePerm) (x := a) (n := n)
      refine ⟨n % d, ?_, Nat.mod_lt n hd_pos, hmod_eq.trans hn⟩
      by_contra h0
      have hmod0 : n % d = 0 := by omega
      have ha_eq : (M.facePerm ^ n) a = a := by
        rw [← hmod_eq, hmod0, pow_zero, Equiv.Perm.one_apply]
      exact z.2 (by rw [← hn, ha_eq, hae])
    have hpow_ne : ∀ k : ℕ, 1 ≤ k → k < d → M.edgeOf ((M.facePerm ^ k) a) ≠ e := by
      intro k hk1 hkd
      have hface : M.faceOf ((M.facePerm ^ k) a) = M.faceOf a :=
        M.faceOf_eq_faceOf_iff.mpr (Or.inl ⟨-(k : ℤ), by simp⟩)
      have hne1 : (M.facePerm ^ k) a ≠ a := fun h => by
        have := Function.iterate_injOn_Iio_minimalPeriod (f := M.facePerm) (x := a)
          hkd hd_pos (by simpa [Equiv.Perm.coe_pow] using h)
        omega
      have hne2 : (M.facePerm ^ k) a ≠ M.τ₀ a := fun h =>
        M.not_sameCycle_facePerm_τ₀ a ⟨(k : ℤ), by simpa using h⟩
      exact havoid _ hface hne1 hne2
    have hchain : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkd : k < d),
        M'.faceOf ⟨(M.facePerm ^ k) a, hpow_ne k hk1 hkd⟩ =
          M'.faceOf ⟨(M.facePerm ^ 1) a, hpow_ne 1 le_rfl (by omega)⟩ := by
      intro k hk1 hkd
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; rfl
        · have hprev := ih (by omega) (by omega)
          set z : M'.Fl := ⟨(M.facePerm ^ k) a, hpow_ne k (by omega) (by omega)⟩
          have hstep : M'.facePerm z = ⟨(M.facePerm ^ (k + 1)) a, hpow_ne (k + 1) hk1 hkd⟩ := by
            apply Subtype.ext
            change deleteTau1Fun M e (M.τ₀ z.1) = (M.facePerm ^ (k + 1)) a
            have hEq : M.τ₁ (M.τ₀ z.1) = (M.facePerm ^ (k + 1)) a := by
              rw [pow_succ', Equiv.Perm.mul_apply]; rfl
            rw [deleteTau1Fun_of_ne M e (hEq.symm ▸ hpow_ne (k + 1) hk1 hkd), hEq]
          rw [← hstep, M'.faceOf_facePerm]
          exact hprev
    rcases M.faceOf_eq_faceOf_iff.mp hyf.symm with hsc | hsc
    · obtain ⟨k, hk1, hkd, hkz⟩ := hex_k y hsc
      have hd2 : 1 < d := by omega
      have ha1 : M.edgeOf (M.facePerm a) ≠ e := by simpa using hpow_ne 1 le_rfl hd2
      refine ⟨ha1, ?_⟩
      have hyeq : y = ⟨(M.facePerm ^ k) a, hpow_ne k hk1 hkd⟩ := Subtype.ext hkz.symm
      rw [hyeq, hchain k hk1 hkd]
      exact congrArg M'.faceOf (Subtype.ext (by simp))
    · have hsc' : M.facePerm.SameCycle a (M'.τ₀ y).1 := by
        change M.facePerm.SameCycle a (M.τ₀ y.1)
        exact (M.sameCycle_facePerm_τ₀_iff.mp (by simpa [M.τ₀_apply_apply] using hsc))
      obtain ⟨k, hk1, hkd, hkz⟩ := hex_k (M'.τ₀ y) hsc'
      have hd2 : 1 < d := by omega
      have ha1 : M.edgeOf (M.facePerm a) ≠ e := by simpa using hpow_ne 1 le_rfl hd2
      refine ⟨ha1, ?_⟩
      rw [← M'.faceOf_τ₀ y]
      have hyeq : M'.τ₀ y = ⟨(M.facePerm ^ k) a, hpow_ne k hk1 hkd⟩ := Subtype.ext hkz.symm
      rw [hyeq, hchain k hk1 hkd]
      exact congrArg M'.faceOf (Subtype.ext (by simp))
  have havoid1 : ∀ w : M.Fl, M.faceOf w = M.faceOf x → w ≠ x → w ≠ M.τ₀ x → M.edgeOf w ≠ e := by
    intro w hw h1 h2 he
    rcases M.edgeOf_eq_edgeOf_iff.mp he.symm with rfl | rfl | rfl | rfl
    · exact h1 rfl
    · exact h2 rfl
    · exact hf12 hw.symm
    · exact hf12 (show M.faceOf x = M.faceOf (M.τ₂ x) by rw [← hw, M.faceOf_τ₀])
  have havoid2 : ∀ w : M.Fl, M.faceOf w = M.faceOf (M.τ₂ x) →
      w ≠ M.τ₂ x → w ≠ M.τ₀ (M.τ₂ x) → M.edgeOf w ≠ e := by
    intro w hw h1 h2 he
    rcases M.edgeOf_eq_edgeOf_iff.mp he.symm with rfl | rfl | rfl | rfl
    · exact hf12 hw
    · exact hf12 (show M.faceOf x = M.faceOf (M.τ₂ x) by rw [← M.faceOf_τ₀ x]; exact hw)
    · exact h1 rfl
    · exact h2 rfl
  refine ⟨hpart1, fun y₁ y₂ hy₁ hy₂ => ?_⟩
  rcases hy₁ with h11 | h12 <;> rcases hy₂ with h21 | h22
  · obtain ⟨ha1, eq1⟩ := hon_face_chain x rfl havoid1 y₁ h11
    obtain ⟨_, eq2⟩ := hon_face_chain x rfl havoid1 y₂ h21
    exact eq1.trans eq2.symm
  · obtain ⟨ha1, eq1⟩ := hon_face_chain x rfl havoid1 y₁ h11
    obtain ⟨ha2, eq2⟩ := hon_face_chain (M.τ₂ x) (M.edgeOf_τ₂ x) havoid2 y₂ h22
    have hlink : (M'.τ₁ (⟨M.facePerm x, ha1⟩ : M'.Fl)) = (⟨M.facePerm (M.τ₂ x), ha2⟩ : M'.Fl) := by
      apply Subtype.ext
      change deleteTau1Fun M e (M.τ₁ (M.τ₀ x)) = M.τ₁ (M.τ₀ (M.τ₂ x))
      rw [deleteTau1Fun_of_eq_of_ne M e (by rw [M.τ₁_apply_apply, M.edgeOf_τ₀])
          (by rw [M.τ₁_apply_apply, ← M.τ₀_τ₂_apply]; exact ha2),
        M.τ₁_apply_apply, M.τ₀_τ₂_apply]
    calc
      M'.faceOf y₁ = M'.faceOf (⟨M.facePerm x, ha1⟩ : M'.Fl) := eq1
      _ = M'.faceOf (M'.τ₁ (⟨M.facePerm x, ha1⟩ : M'.Fl)) := (M'.faceOf_τ₁ _).symm
      _ = M'.faceOf (⟨M.facePerm (M.τ₂ x), ha2⟩ : M'.Fl) := congrArg M'.faceOf hlink
      _ = M'.faceOf y₂ := eq2.symm
  · obtain ⟨ha2, eq1⟩ := hon_face_chain (M.τ₂ x) (M.edgeOf_τ₂ x) havoid2 y₁ h12
    obtain ⟨ha1, eq2⟩ := hon_face_chain x rfl havoid1 y₂ h21
    have hlink : (M'.τ₁ (⟨M.facePerm x, ha1⟩ : M'.Fl)) = (⟨M.facePerm (M.τ₂ x), ha2⟩ : M'.Fl) := by
      apply Subtype.ext
      change deleteTau1Fun M e (M.τ₁ (M.τ₀ x)) = M.τ₁ (M.τ₀ (M.τ₂ x))
      rw [deleteTau1Fun_of_eq_of_ne M e (by rw [M.τ₁_apply_apply, M.edgeOf_τ₀])
          (by rw [M.τ₁_apply_apply, ← M.τ₀_τ₂_apply]; exact ha2),
        M.τ₁_apply_apply, M.τ₀_τ₂_apply]
    calc
      M'.faceOf y₁ = M'.faceOf (⟨M.facePerm (M.τ₂ x), ha2⟩ : M'.Fl) := eq1
      _ = M'.faceOf (M'.τ₁ (⟨M.facePerm x, ha1⟩ : M'.Fl)) := congrArg M'.faceOf hlink.symm
      _ = M'.faceOf (⟨M.facePerm x, ha1⟩ : M'.Fl) := M'.faceOf_τ₁ _
      _ = M'.faceOf y₂ := eq2.symm
  · obtain ⟨ha2, eq1⟩ := hon_face_chain (M.τ₂ x) (M.edgeOf_τ₂ x) havoid2 y₁ h12
    obtain ⟨_, eq2⟩ := hon_face_chain (M.τ₂ x) (M.edgeOf_τ₂ x) havoid2 y₂ h22
    exact eq1.trans eq2.symm

/-- Single-edge contraction graph `G / ab` on `{v : V // v ≠ b}`: vertex `a` absorbs all neighbors
of `b` (other than `a` itself). -/
def contractEdgeGraph {V : Type*} (G : SimpleGraph V) (a b : V) :
    SimpleGraph {v : V // v ≠ b} where
  Adj u v := u ≠ v ∧
    (G.Adj u.1 v.1 ∨ (u.1 = a ∧ G.Adj b v.1) ∨ (v.1 = a ∧ G.Adj u.1 b))
  symm := ⟨by
    rintro u v ⟨hne, h | ⟨rfl, h⟩ | ⟨rfl, h⟩⟩
    · exact ⟨hne.symm, Or.inl h.symm⟩
    · exact ⟨hne.symm, Or.inr (Or.inr ⟨rfl, h.symm⟩)⟩
    · exact ⟨hne.symm, Or.inr (Or.inl ⟨rfl, h.symm⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization in `contractEdgeGraph`. -/
theorem contractEdgeGraph_adj {V : Type*} {G : SimpleGraph V} {a b : V}
    {u v : {v : V // v ≠ b}} :
    (contractEdgeGraph G a b).Adj u v ↔
      u ≠ v ∧ (G.Adj u.1 v.1 ∨ (u.1 = a ∧ G.Adj b v.1) ∨ (v.1 = a ∧ G.Adj u.1 b)) := by
  rfl

/-- **Edge-contraction closure of `HasEulerGenusLe`**: contracting any edge `G.Adj a b` never
increases Euler genus. -/
theorem HasEulerGenusLe.contractEdge {V : Type*} [Finite V] {G : SimpleGraph V}
    {g : ℕ} {a b : V} (hab : G.Adj a b) (hG : HasEulerGenusLe G g) :
    HasEulerGenusLe (contractEdgeGraph G a b) g := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨M, ι, hdef, hloop, _, hadj, _⟩ := exists_simple_flagMap_of_hasEulerGenusLe hG
  have ha_ne : ∃ w, G.Adj a w := ⟨b, hab⟩
  have hb_ne : ∃ w, G.Adj b w := ⟨a, hab.symm⟩
  obtain ⟨_, x, hxa, hxb⟩ := (flagUnderlyingGraph_adj M).mp ((hadj a b ha_ne hb_ne).mp hab)
  let e : M.Edge := M.edgeOf x
  let ed : (flagDual M).Edge := (flagDualEdgeEquiv M).symm e
  have hed : (flagDual M).edgeOf x = ed :=
    (flagDualEdgeEquiv M).injective (by rw [flagDualEdgeEquiv_edgeOf, Equiv.apply_symm_apply])
  have hf12d : (flagDual M).faceOf x ≠ (flagDual M).faceOf ((flagDual M).τ₂ x) := by
    intro heq
    have h1 := congrArg (flagDualFaceEquiv M) heq
    have hL := flagDualFaceEquiv_faceOf M x
    have hR := flagDualFaceEquiv_faceOf M ((flagDual M).τ₂ x)
    exact hloop x (hL.symm.trans (h1.trans hR))
  obtain ⟨hmerge1, hmerge2⟩ := flagDeleteEdge_face_merge (flagDual M) x hf12d
  let M' := flagContractEdge M e
  have hdef' : flagEulerDefect M' ≤ (g : ℤ) := le_trans (flagContractEdge_eulerDefect_le M e) hdef
  have hM'_fl : ∀ y : M.Fl, M.edgeOf y ≠ e → (flagDual M).edgeOf y ≠ ed := fun y hy h =>
    hy (by
      have := congrArg (flagDualEdgeEquiv M) h
      rwa [flagDualEdgeEquiv_edgeOf, Equiv.apply_symm_apply] at this)
  have hnoniso_u : ∀ {u v : {w : V // w ≠ b}}, (contractEdgeGraph G a b).Adj u v →
      ∃ w : V, G.Adj u.1 w := by
    intro u v huv
    rcases (contractEdgeGraph_adj.mp huv).2 with h | ⟨hua, _⟩ | ⟨_, hub⟩
    · exact ⟨v.1, h⟩
    · exact hua ▸ ha_ne
    · exact ⟨b, hub⟩
  have hflag_of_edge : ∀ (u v : {w : V // w ≠ b}) (huv : (contractEdgeGraph G a b).Adj u v),
      ∃ y : M.Fl, M.edgeOf y ≠ e ∧
        (M.vertexOf y = ι ⟨u.1, hnoniso_u huv⟩ ∨ (u.1 = a ∧ M.vertexOf y = ι ⟨b, hb_ne⟩)) ∧
        (M.vertexOf (M.τ₀ y) = ι ⟨v.1, hnoniso_u huv.symm⟩ ∨
          (v.1 = a ∧ M.vertexOf (M.τ₀ y) = ι ⟨b, hb_ne⟩)) := by
    intro u v huv
    obtain ⟨hne, hcase⟩ := contractEdgeGraph_adj.mp huv
    have hne_val : u.1 ≠ v.1 := fun h => hne (Subtype.ext h)
    have hnot_e : ∀ y : M.Fl,
        ({M.vertexOf y, M.vertexOf (M.τ₀ y)} : Set M.Vertex) ≠ {ι ⟨a, ha_ne⟩, ι ⟨b, hb_ne⟩} →
        M.edgeOf y ≠ e := by
      intro y hp heq
      apply hp
      rw [← hxa, ← hxb]
      rcases M.edgeOf_eq_edgeOf_iff.mp heq.symm with rfl | rfl | rfl | rfl
      · rfl
      · rw [M.τ₀_apply_apply, Set.pair_comm]
      · rw [M.vertexOf_τ₂, M.τ₀_τ₂_apply, M.vertexOf_τ₂]
      · rw [M.τ₀_apply_apply, M.τ₀_τ₂_apply, M.vertexOf_τ₂, M.vertexOf_τ₂, Set.pair_comm]
    rcases hcase with hGuv | ⟨hua, hGbv⟩ | ⟨hva, hGub⟩
    · obtain ⟨_, y, hyu, hyv⟩ :=
        (flagUnderlyingGraph_adj M).mp ((hadj u.1 v.1 ⟨v.1, hGuv⟩ ⟨u.1, hGuv.symm⟩).mp hGuv)
      refine ⟨y, hnot_e y (fun hp => ?_), Or.inl hyu, Or.inl hyv⟩
      have hu_in : ι ⟨u.1, ⟨v.1, hGuv⟩⟩ ∈ ({ι ⟨a, ha_ne⟩, ι ⟨b, hb_ne⟩} : Set M.Vertex) := by
        rw [← hp, ← hyu]; exact Set.mem_insert _ _
      have hv_in : ι ⟨v.1, ⟨u.1, hGuv.symm⟩⟩ ∈ ({ι ⟨a, ha_ne⟩, ι ⟨b, hb_ne⟩} : Set M.Vertex) := by
        rw [← hp, ← hyv]; exact Set.mem_insert_of_mem _ rfl
      rcases hu_in with h1 | h1
      · rcases hv_in with h2 | h2
        · exact hne_val (by simpa using congrArg Subtype.val (ι.injective (h1.trans h2.symm)))
        · exact v.2 (by simpa using congrArg Subtype.val (ι.injective h2))
      · exact u.2 (by simpa using congrArg Subtype.val (ι.injective h1))
    · obtain ⟨_, y, hyb, hyv⟩ :=
        (flagUnderlyingGraph_adj M).mp ((hadj b v.1 hb_ne ⟨b, hGbv.symm⟩).mp hGbv)
      refine ⟨y, hnot_e y (fun hp => ?_), Or.inr ⟨hua, hyb⟩, Or.inl hyv⟩
      have hv_in : ι ⟨v.1, ⟨b, hGbv.symm⟩⟩ ∈ ({ι ⟨a, ha_ne⟩, ι ⟨b, hb_ne⟩} : Set M.Vertex) := by
        rw [← hp, ← hyv]; exact Set.mem_insert_of_mem _ rfl
      rcases hv_in with h2 | h2
      · exact hne_val (hua.trans (congrArg Subtype.val (ι.injective h2)).symm)
      · exact v.2 (congrArg Subtype.val (ι.injective h2))
    · obtain ⟨_, y, hyu, hyb⟩ :=
        (flagUnderlyingGraph_adj M).mp ((hadj u.1 b ⟨b, hGub⟩ hb_ne).mp hGub)
      refine ⟨y, hnot_e y (fun hp => ?_), Or.inl hyu, Or.inr ⟨hva, hyb⟩⟩
      have hu_in : ι ⟨u.1, ⟨b, hGub⟩⟩ ∈ ({ι ⟨a, ha_ne⟩, ι ⟨b, hb_ne⟩} : Set M.Vertex) := by
        rw [← hp, ← hyu]; exact Set.mem_insert _ _
      rcases hu_in with h1 | h1
      · exact hne_val ((congrArg Subtype.val (ι.injective h1)).trans hva.symm)
      · exact u.2 (congrArg Subtype.val (ι.injective h1))
  have hvertex_eq : ∀ (y₁ y₂ : (flagDeleteEdge (flagDual M) ed).Fl),
      M'.vertexOf y₁ = M'.vertexOf y₂ ↔
        (flagDeleteEdge (flagDual M) ed).faceOf y₁ =
          (flagDeleteEdge (flagDual M) ed).faceOf y₂ := fun y₁ y₂ => by
    constructor
    · intro h
      have h' := congrArg (flagDualVertexEquiv (flagDeleteEdge (flagDual M) ed)) h
      have hl := flagDualVertexEquiv_vertexOf (flagDeleteEdge (flagDual M) ed) y₁
      have hr := flagDualVertexEquiv_vertexOf (flagDeleteEdge (flagDual M) ed) y₂
      exact hl.symm.trans (h'.trans hr)
    · intro h
      apply (flagDualVertexEquiv (flagDeleteEdge (flagDual M) ed)).injective
      have hl := flagDualVertexEquiv_vertexOf (flagDeleteEdge (flagDual M) ed) y₁
      have hr := flagDualVertexEquiv_vertexOf (flagDeleteEdge (flagDual M) ed) y₂
      exact hl.trans (h.trans hr.symm)
  have hnoniso_vert : ∀ u : {w : {v : V // v ≠ b} // ∃ z, (contractEdgeGraph G a b).Adj w z},
      ∃ w : V, G.Adj u.1.1 w := fun u => let ⟨_, hz⟩ := u.2; hnoniso_u hz
  have hflag_of_vert : ∀ u : {w : {v : V // v ≠ b} // ∃ z, (contractEdgeGraph G a b).Adj w z},
      ∃ y : (flagDeleteEdge (flagDual M) ed).Fl,
        M.vertexOf y.1 = ι ⟨u.1.1, hnoniso_vert u⟩ ∨
          (u.1.1 = a ∧ M.vertexOf y.1 = ι ⟨b, hb_ne⟩) := by
    intro u
    obtain ⟨z, hz⟩ := u.2
    obtain ⟨y, hyne, hyu, _⟩ := hflag_of_edge u.1 z hz
    exact ⟨⟨y, hM'_fl y hyne⟩, hyu⟩
  let φfun : {w : {v : V // v ≠ b} // ∃ z, (contractEdgeGraph G a b).Adj w z} → M'.Vertex :=
    fun u => M'.vertexOf (Classical.choose (hflag_of_vert u))
  have hMd_face : ∀ z : M.Fl,
      (flagDual M).faceOf z = (flagDualFaceEquiv M).symm (M.vertexOf z) :=
    fun z => (flagDualFaceEquiv M).injective (by
      exact (flagDualFaceEquiv_faceOf M z).trans ((flagDualFaceEquiv M).apply_symm_apply _).symm)
  have hx1 : (flagDual M).faceOf x = (flagDualFaceEquiv M).symm (ι ⟨a, ha_ne⟩) :=
    (hMd_face x).trans (congrArg _ hxa)
  have hx2 : (flagDual M).faceOf ((flagDual M).τ₂ x) =
      (flagDualFaceEquiv M).symm (ι ⟨b, hb_ne⟩) :=
    (hMd_face (M.τ₀ x)).trans (congrArg _ hxb)
  have hcast_face_aux : ∀ (e₁ e₂ : (flagDual M).Edge) (he : e₁ = e₂)
      (y₁ y₂ : (flagDeleteEdge (flagDual M) e₁).Fl),
      (flagDeleteEdge (flagDual M) e₁).faceOf y₁ =
          (flagDeleteEdge (flagDual M) e₁).faceOf y₂ ↔
        (flagDeleteEdge (flagDual M) e₂).faceOf ⟨y₁.1, he ▸ y₁.2⟩ =
          (flagDeleteEdge (flagDual M) e₂).faceOf ⟨y₂.1, he ▸ y₂.2⟩ := by
    intro e₁ e₂ he y₁ y₂
    subst he
    rfl
  have hcast_face := hcast_face_aux ed ((flagDual M).edgeOf x) hed.symm
  have hface_match : ∀ (y : (flagDeleteEdge (flagDual M) ed).Fl)
      (u : {w : {v : V // v ≠ b} // ∃ z, (contractEdgeGraph G a b).Adj w z}),
      (M.vertexOf y.1 = ι ⟨u.1.1, hnoniso_vert u⟩ ∨
        (u.1.1 = a ∧ M.vertexOf y.1 = ι ⟨b, hb_ne⟩)) →
      M'.vertexOf y = φfun u := by
    intro y u hyu
    let y₀ := Classical.choose (hflag_of_vert u)
    have hy₀ := Classical.choose_spec (hflag_of_vert u)
    change M'.vertexOf y = M'.vertexOf y₀
    rw [hvertex_eq, hcast_face]
    by_cases hua : u.1.1 = a
    · have h1 : (flagDual M).faceOf y.1 ∈
          ({(flagDual M).faceOf x, (flagDual M).faceOf ((flagDual M).τ₂ x)} :
            Set (flagDual M).Face) := by
        rcases hyu with h | ⟨_, h⟩
        · left
          refine (hMd_face y.1).trans ((congrArg _ h).trans ?_)
          exact hx1.symm ▸ congrArg (fun t => (flagDualFaceEquiv M).symm (ι t)) (Subtype.ext hua)
        · right
          exact (hMd_face y.1).trans ((congrArg _ h).trans hx2.symm)
      have h2 : (flagDual M).faceOf y₀.1 ∈
          ({(flagDual M).faceOf x, (flagDual M).faceOf ((flagDual M).τ₂ x)} :
            Set (flagDual M).Face) := by
        rcases hy₀ with h | ⟨_, h⟩
        · left
          refine (hMd_face y₀.1).trans ((congrArg _ h).trans ?_)
          exact hx1.symm ▸ congrArg (fun t => (flagDualFaceEquiv M).symm (ι t)) (Subtype.ext hua)
        · right
          exact (hMd_face y₀.1).trans ((congrArg _ h).trans hx2.symm)
      exact hmerge2 ⟨y.1, hed.symm ▸ y.2⟩ ⟨y₀.1, hed.symm ▸ y₀.2⟩ h1 h2
    · have hy1 : M.vertexOf y.1 = ι ⟨u.1.1, hnoniso_vert u⟩ :=
        hyu.elim id (fun h => absurd h.1 hua)
      have hy2 : M.vertexOf y₀.1 = ι ⟨u.1.1, hnoniso_vert u⟩ :=
        hy₀.elim id (fun h => absurd h.1 hua)
      have hnot_old : (flagDual M).faceOf y.1 ∉
          ({(flagDual M).faceOf x, (flagDual M).faceOf ((flagDual M).τ₂ x)} :
            Set (flagDual M).Face) := by
        rintro (h | h)
        · have h' := (hMd_face y.1).symm.trans (h.trans hx1)
          rw [hy1] at h'
          exact hua (congrArg Subtype.val (ι.injective ((flagDualFaceEquiv M).symm.injective h')))
        · have h' := (hMd_face y.1).symm.trans (h.trans hx2)
          rw [hy1] at h'
          exact u.1.2 (congrArg Subtype.val
            (ι.injective ((flagDualFaceEquiv M).symm.injective h')))
      exact (hmerge1 ⟨y.1, hed.symm ▸ y.2⟩ ⟨y₀.1, hed.symm ▸ y₀.2⟩ hnot_old).mpr
        ((hMd_face y.1).trans ((congrArg _ (hy1.trans hy2.symm)).trans (hMd_face y₀.1).symm))
  have hφ_inj : Function.Injective φfun := by
    intro u₁ u₂ heq
    let y₁ := Classical.choose (hflag_of_vert u₁)
    have hy₁ := Classical.choose_spec (hflag_of_vert u₁)
    let y₂ := Classical.choose (hflag_of_vert u₂)
    have hy₂ := Classical.choose_spec (hflag_of_vert u₂)
    have hfeq : (flagDeleteEdge (flagDual M) ((flagDual M).edgeOf x)).faceOf ⟨y₁.1,
      hed.symm ▸ y₁.2⟩ =
        (flagDeleteEdge (flagDual M) ((flagDual M).edgeOf x)).faceOf ⟨y₂.1, hed.symm ▸ y₂.2⟩ :=
      (hcast_face y₁ y₂).mp ((hvertex_eq y₁ y₂).mp heq)
    by_cases h1a : u₁.1.1 = a
    · by_cases h2a : u₂.1.1 = a
      · exact Subtype.ext (Subtype.ext (h1a.trans h2a.symm))
      · exfalso
        have hy2 : M.vertexOf y₂.1 = ι ⟨u₂.1.1, hnoniso_vert u₂⟩ :=
          hy₂.elim id (fun h => absurd h.1 h2a)
        have hnot2 : (flagDual M).faceOf y₂.1 ∉
            ({(flagDual M).faceOf x, (flagDual M).faceOf ((flagDual M).τ₂ x)} :
              Set (flagDual M).Face) := by
          rintro (h | h)
          · have h' := (hMd_face y₂.1).symm.trans (h.trans hx1)
            rw [hy2] at h'
            exact h2a (congrArg Subtype.val
              (ι.injective ((flagDualFaceEquiv M).symm.injective h')))
          · have h' := (hMd_face y₂.1).symm.trans (h.trans hx2)
            rw [hy2] at h'
            exact u₂.1.2 (congrArg Subtype.val
              (ι.injective ((flagDualFaceEquiv M).symm.injective h')))
        have hEqf := (hmerge1 ⟨y₂.1, hed.symm ▸ y₂.2⟩ ⟨y₁.1, hed.symm ▸ y₁.2⟩ hnot2).mp hfeq.symm
        have hveq : M.vertexOf y₂.1 = M.vertexOf y₁.1 :=
          (flagDualFaceEquiv M).symm.injective
            ((hMd_face y₂.1).symm.trans (hEqf.trans (hMd_face y₁.1)))
        rcases hy₁ with h | ⟨_, h⟩
        · rw [hy2, h] at hveq
          have hv : u₂.1.1 = u₁.1.1 :=
            congrArg (fun p : {v : V // ∃ w, G.Adj v w} => p.1) (ι.injective hveq)
          exact h2a (hv.trans h1a)
        · rw [hy2, h] at hveq
          have hv : u₂.1.1 = b := congrArg Subtype.val (ι.injective hveq)
          exact u₂.1.2 hv
    · have hy1 : M.vertexOf y₁.1 = ι ⟨u₁.1.1, hnoniso_vert u₁⟩ :=
        hy₁.elim id (fun h => absurd h.1 h1a)
      have hnot1 : (flagDual M).faceOf y₁.1 ∉
          ({(flagDual M).faceOf x, (flagDual M).faceOf ((flagDual M).τ₂ x)} :
            Set (flagDual M).Face) := by
        rintro (h | h)
        · have h' := (hMd_face y₁.1).symm.trans (h.trans hx1)
          rw [hy1] at h'
          exact h1a (congrArg Subtype.val (ι.injective ((flagDualFaceEquiv M).symm.injective h')))
        · have h' := (hMd_face y₁.1).symm.trans (h.trans hx2)
          rw [hy1] at h'
          exact u₁.1.2 (congrArg Subtype.val
            (ι.injective ((flagDualFaceEquiv M).symm.injective h')))
      have hEqf := (hmerge1 ⟨y₁.1, hed.symm ▸ y₁.2⟩ ⟨y₂.1, hed.symm ▸ y₂.2⟩ hnot1).mp hfeq
      have hveq : M.vertexOf y₁.1 = M.vertexOf y₂.1 :=
        (flagDualFaceEquiv M).symm.injective
          ((hMd_face y₁.1).symm.trans (hEqf.trans (hMd_face y₂.1)))
      rcases hy₂ with h | ⟨_, h⟩
      · rw [hy1, h] at hveq
        have hv : u₁.1.1 = u₂.1.1 :=
          congrArg (fun p : {v : V // ∃ w, G.Adj v w} => p.1) (ι.injective hveq)
        exact Subtype.ext (Subtype.ext hv)
      · rw [hy1, h] at hveq
        have hv : u₁.1.1 = b := congrArg Subtype.val (ι.injective hveq)
        exact absurd hv u₁.1.2
  rw [hasEulerGenusLe_iff]
  refine ⟨M', ⟨φfun, hφ_inj⟩, hdef', fun u v hu hv huv => ?_⟩
  obtain ⟨y, hyne, hyu, hyv⟩ := hflag_of_edge u v huv
  have hyd : (flagDual M).edgeOf y ≠ ed := hM'_fl y hyne
  rw [flagUnderlyingGraph_adj]
  refine ⟨fun heq => (contractEdgeGraph_adj.mp huv).1 (congrArg Subtype.val (hφ_inj heq)),
    (⟨y, hyd⟩ : M'.Fl), hface_match ⟨y, hyd⟩ ⟨u, hu⟩ hyu, ?_⟩
  have hτ₀ : M'.τ₀ (⟨y, hyd⟩ : M'.Fl) =
      (⟨M.τ₀ y, hM'_fl (M.τ₀ y) (by rwa [M.edgeOf_τ₀])⟩ : M'.Fl) := rfl
  rw [hτ₀]
  exact hface_match ⟨M.τ₀ y, _⟩ ⟨v, hv⟩ hyv

/-- Standard minor model: `H` is a minor of `G` if each vertex `w` of `H` maps to a nonempty
connected branch set `branch w ⊆ V(G)`, pairwise disjoint, with an edge between `branch w₁` and
`branch w₂` whenever `H.Adj w₁ w₂`. -/
def IsMinorOf {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) :
    Prop :=
  ∃ branch : W → Finset V,
    (∀ w : W, (branch w).Nonempty ∧ (G.induce (branch w : Set V)).Connected) ∧
    (∀ w₁ w₂ : W, w₁ ≠ w₂ → Disjoint (branch w₁) (branch w₂)) ∧
    (∀ w₁ w₂ : W, H.Adj w₁ w₂ → ∃ u ∈ branch w₁, ∃ v ∈ branch w₂, G.Adj u v)

/-- Characterization of `IsMinorOf`. -/
theorem isMinorOf_iff {W V : Type*} {H : SimpleGraph W}
    {G : SimpleGraph V} :
    IsMinorOf H G ↔
      ∃ branch : W → Finset V,
        (∀ w : W, (branch w).Nonempty ∧ (G.induce (branch w : Set V)).Connected) ∧
        (∀ w₁ w₂ : W, w₁ ≠ w₂ → Disjoint (branch w₁) (branch w₂)) ∧
        (∀ w₁ w₂ : W, H.Adj w₁ w₂ → ∃ u ∈ branch w₁, ∃ v ∈ branch w₂, G.Adj u v) := by
  rfl

/-- **Full minor closure of `HasEulerGenusLe`**: if `H` is a minor of `G` and `HasEulerGenusLe G g`,
then `HasEulerGenusLe H g`. -/
theorem HasEulerGenusLe.of_minor {W V : Type*} [Finite W] [Finite V]
    {H : SimpleGraph W} {G : SimpleGraph V} {g : ℕ}
    (hminor : IsMinorOf H G) (hG : HasEulerGenusLe G g) : HasEulerGenusLe H g := by
  classical
  have := Fintype.ofFinite W
  have := Fintype.ofFinite V
  -- Induct on the total excess size `∑ w, ((branch w).card - 1)` over all graphs `G`!
  suffices h : ∀ k : ℕ, ∀ {U : Type} [Fintype U] (G₀ : SimpleGraph U),
      HasEulerGenusLe G₀ g →
      ∀ branch : W → Finset U,
        (∑ w : W, ((branch w).card - 1)) = k →
        (∀ w : W, (branch w).Nonempty ∧ (G₀.induce (branch w : Set U)).Connected) →
        (∀ w₁ w₂ : W, w₁ ≠ w₂ → Disjoint (branch w₁) (branch w₂)) →
        (∀ w₁ w₂ : W, H.Adj w₁ w₂ → ∃ u ∈ branch w₁, ∃ v ∈ branch w₂, G₀.Adj u v) →
        HasEulerGenusLe H g by
    -- Move `G` to `Fin (Fintype.card V)` in `Type 0` so the induction quantifies over `U : Type`.
    let e := Fintype.equivFin V
    let Gfin : SimpleGraph (Fin (Fintype.card V)) := G.comap e.symm
    let iso : G ≃g Gfin :=
      { toEquiv := e
        map_rel_iff' := by intro a b; change G.Adj (e.symm (e a)) (e.symm (e b)) ↔ G.Adj a b; simp }
    obtain ⟨branch, hconn, hdisj, hedge⟩ := hminor
    refine h (∑ w : W, (((branch w).image e).card - 1)) Gfin (hG.of_iso iso)
      (fun w => (branch w).image e) rfl ?_ ?_ ?_
    · intro w
      refine ⟨(hconn w).1.image e, ?_⟩
      have : Nonempty ((((branch w).image e : Finset _) : Set _)) :=
        let ⟨v, hv⟩ := (hconn w).1; ⟨⟨e v, Finset.mem_coe.mpr (Finset.mem_image_of_mem e hv)⟩⟩
      refine ⟨fun x y => ?_⟩
      obtain ⟨vx, hvx, hx⟩ := Finset.mem_image.mp (Finset.mem_coe.mp x.2)
      obtain ⟨vy, hvy, hy⟩ := Finset.mem_image.mp (Finset.mem_coe.mp y.2)
      obtain ⟨p⟩ := (hconn w).2 ⟨vx, hvx⟩ ⟨vy, hvy⟩
      have hlift : ∀ {a b : (branch w : Set V)} (q : (G.induce (branch w : Set V)).Walk a b),
          (Gfin.induce (((branch w).image e : Finset _) : Set _)).Reachable
            ⟨e a.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem e a.2)⟩
            ⟨e b.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem e b.2)⟩ := by
        intro a b q
        induction q with
        | nil => exact Reachable.refl _
        | @cons u₁ u₂ u₃ h12 _ ihq =>
          have hstep : (Gfin.induce (((branch w).image e : Finset _) : Set _)).Adj
              ⟨e u₁.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem e u₁.2)⟩
              ⟨e u₂.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem e u₂.2)⟩ := by
            simpa [Gfin] using h12
          exact (Adj.reachable hstep).trans ihq
      have hr := hlift p
      have hx' : (⟨e vx, Finset.mem_coe.mpr (Finset.mem_image_of_mem e hvx)⟩ :
          (((branch w).image e : Finset _) : Set _)) = x := Subtype.ext hx
      have hy' : (⟨e vy, Finset.mem_coe.mpr (Finset.mem_image_of_mem e hvy)⟩ :
          (((branch w).image e : Finset _) : Set _)) = y := Subtype.ext hy
      rwa [hx', hy'] at hr
    · intro w₁ w₂ hne
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨v₂, hv₂, heq⟩ := Finset.mem_image.mp hx2
      exact Finset.disjoint_left.mp (hdisj w₁ w₂ hne) hv₁ (e.injective heq ▸ hv₂)
    · intro w₁ w₂ hadj
      obtain ⟨u, hu, v, hv, huv⟩ := hedge w₁ w₂ hadj
      exact ⟨e u, Finset.mem_image_of_mem e hu, e v, Finset.mem_image_of_mem e hv,
        by simpa [Gfin] using huv⟩
  intro k
  induction k with
  | zero =>
    intro U _ G₀ hG₀ branch hk hconn hdisj hedge
    have hcard1 : ∀ w : W, (branch w).card = 1 := fun w => by
      have hle : (branch w).card - 1 = 0 :=
        Nat.eq_zero_of_le_zero (hk ▸ Finset.single_le_sum (f := fun x => (branch x).card - 1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))
      have hpos : 0 < (branch w).card := (hconn w).1.card_pos
      omega
    let f : W → U := fun w => Classical.choose (hconn w).1
    have hf_mem : ∀ w, f w ∈ branch w := fun w => Classical.choose_spec (hconn w).1
    have hf_eq : ∀ w, branch w = {f w} := fun w => by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp (hcard1 w)
      have : f w = a := Finset.mem_singleton.mp (ha ▸ hf_mem w)
      rwa [this]
    have hf_inj : Function.Injective f := fun w₁ w₂ heq => by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj w₁ w₂ hne) (hf_mem w₁) (heq ▸ hf_mem w₂)
    -- `H` is a subgraph of `G₀.induce (Set.range f) ≃g H'`, hence `HasEulerGenusLe H g`!
    let Gsub : SimpleGraph W := G₀.comap f
    have hHle : H ≤ Gsub := by
      intro w₁ w₂ hadj
      obtain ⟨u, hu, v, hv, huv⟩ := hedge w₁ w₂ hadj
      rw [hf_eq] at hu hv
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv] at huv
      exact huv
    have hGsub : HasEulerGenusLe Gsub g := by
      let iso : G₀.induce (Set.range f) ≃g Gsub :=
        { toEquiv := (Equiv.ofInjective f hf_inj).symm
          map_rel_iff' := by
            intro x y
            change G₀.Adj (f ((Equiv.ofInjective f hf_inj).symm x))
              (f ((Equiv.ofInjective f hf_inj).symm y)) ↔ G₀.Adj x.1 y.1
            have hx : f ((Equiv.ofInjective f hf_inj).symm x) = x.1 :=
              congrArg Subtype.val ((Equiv.ofInjective f hf_inj).apply_symm_apply x)
            have hy : f ((Equiv.ofInjective f hf_inj).symm y) = y.1 :=
              congrArg Subtype.val ((Equiv.ofInjective f hf_inj).apply_symm_apply y)
            rw [hx, hy] }
      exact (hG₀.induce (Set.range f)).of_iso iso
    exact hGsub.mono_graph hHle
  | succ k ih =>
    intro U _ G₀ hG₀ branch hk hconn hdisj hedge
    -- Find some `w₀` with `(branch w₀).card ≥ 2`.
    have hex : ∃ w₀ : W, 2 ≤ (branch w₀).card := by
      by_contra hall
      push Not at hall
      have h0 : ∑ w : W, ((branch w).card - 1) = 0 :=
        Finset.sum_eq_zero fun w _ => by have := hall w; omega
      omega
    obtain ⟨w₀, hw₀⟩ := hex
    -- Since `G₀[branch w₀]` is connected and has `≥ 2` vertices, pick an edge `G₀.Adj a b` inside!
    obtain ⟨a, ha, b, hb, hab_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (branch w₀).card)
    obtain ⟨p⟩ := (hconn w₀).2 ⟨a, ha⟩ ⟨b, hb⟩
    have hex_edge : ∃ a' ∈ branch w₀, ∃ b' ∈ branch w₀, G₀.Adj a' b' := by
      cases p with
      | nil => exact absurd rfl hab_ne
      | @cons _ u₁ _ h1 _ => exact ⟨a, ha, u₁.1, u₁.2, h1⟩
    obtain ⟨a', ha', b', hb', hab'⟩ := hex_edge
    have hab'_ne : a' ≠ b' := hab'.ne
    -- Contract `a' — b'` in `G₀`!
    set G₁ := contractEdgeGraph G₀ a' b'
    have hG₁ : HasEulerGenusLe G₁ g := hG₀.contractEdge hab'
    let branch' : W → Finset {u : U // u ≠ b'} :=
      fun w => Finset.univ.filter fun u => u.1 ∈ branch w
    have hcard_w₀ : (branch' w₀).card + 1 = (branch w₀).card := by
      have himg : (branch' w₀).image Subtype.val = (branch w₀).erase b' := by
        ext u
        simp only [Finset.mem_image, branch', Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        exact ⟨fun ⟨x, hx, hEq⟩ => ⟨hEq ▸ x.2, hEq ▸ hx⟩, fun ⟨hne, hu⟩ => ⟨⟨u, hne⟩, hu, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg,
        Finset.card_erase_of_mem hb']
      have := (hconn w₀).1.card_pos; omega
    have hcard_other : ∀ w : W, w ≠ w₀ → (branch' w).card = (branch w).card := by
      intro w hne
      have hb_not : b' ∉ branch w := fun h => Finset.disjoint_left.mp (hdisj w₀ w hne.symm) hb' h
      have himg : (branch' w).image Subtype.val = branch w := by
        ext u
        simp only [Finset.mem_image, branch', Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨x, hx, hEq⟩ => hEq ▸ hx,
          fun hu => ⟨⟨u, fun h => hb_not (h ▸ hu)⟩, hu, rfl⟩⟩
      rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg]
    have hsum' : ∑ w : W, ((branch' w).card - 1) = k := by
      have h1 := Finset.add_sum_erase (s := (Finset.univ : Finset W))
        (f := fun w => (branch' w).card - 1) (a := w₀) (Finset.mem_univ w₀)
      have h2 := Finset.add_sum_erase (s := (Finset.univ : Finset W))
        (f := fun w => (branch w).card - 1) (a := w₀) (Finset.mem_univ w₀)
      have heq_rest : ∑ w ∈ Finset.univ.erase w₀, ((branch' w).card - 1) =
          ∑ w ∈ Finset.univ.erase w₀, ((branch w).card - 1) :=
        Finset.sum_congr rfl fun w hw => by rw [hcard_other w (Finset.ne_of_mem_erase hw)]
      omega
    refine ih G₁ hG₁ branch' hsum' ?_ ?_ ?_
    · intro w
      have hne' : (branch' w).Nonempty := by
        by_cases hw : w = w₀
        · subst hw; exact ⟨⟨a', hab'_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩⟩
        · obtain ⟨u, hu⟩ := (hconn w).1
          have hub : u ≠ b' :=
            fun h => Finset.disjoint_left.mp (hdisj w₀ w (Ne.symm hw)) hb' (h ▸ hu)
          exact ⟨⟨u, hub⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      refine ⟨hne', ?_⟩
      have : Nonempty (branch' w : Set {u : U // u ≠ b'}) := let ⟨x, hx⟩ := hne'; ⟨⟨x, hx⟩⟩
      refine ⟨fun x y => ?_⟩
      have hx_mem : x.1.1 ∈ branch w := (Finset.mem_filter.mp (Finset.mem_coe.mp x.2)).2
      have hy_mem : y.1.1 ∈ branch w := (Finset.mem_filter.mp (Finset.mem_coe.mp y.2)).2
      obtain ⟨p⟩ := (hconn w).2 ⟨x.1.1, hx_mem⟩ ⟨y.1.1, hy_mem⟩
      -- Map any walk in `G₀[branch w]` to `G₁[branch' w]` by replacing `b'` with `a'`!
      let mapV (z : (branch w : Set U)) : (branch' w : Set {u : U // u ≠ b'}) :=
        if hz : z.1 = b' then
          ⟨⟨a', hab'_ne⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by
              have hw0 : w = w₀ := by
                by_contra hne
                exact Finset.disjoint_left.mp (hdisj w₀ w (Ne.symm hne)) hb' (hz ▸ z.2)
              exact hw0 ▸ ha'⟩)⟩
        else ⟨⟨z.1, hz⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩)⟩
      have hwalk_lift : ∀ {u₁ u₂ : (branch w : Set U)}
        (q : (G₀.induce (branch w : Set U)).Walk u₁ u₂),
          (G₁.induce (branch' w : Set {u : U // u ≠ b'})).Reachable (mapV u₁) (mapV u₂) := by
        intro u₁ u₂ q
        induction q with
        | nil => exact Reachable.refl _
        | @cons v₁ v₂ v₃ h12 _ ihq =>
          have hstep : (G₁.induce (branch' w : Set {u : U // u ≠
            b'})).Reachable (mapV v₁) (mapV v₂) := by
            by_cases hm : mapV v₁ = mapV v₂
            · rw [hm]
            · apply Adj.reachable
              change G₁.Adj (mapV v₁).1 (mapV v₂).1
              rw [contractEdgeGraph_adj]
              refine ⟨fun h => hm (Subtype.ext h), ?_⟩
              dsimp only [mapV]
              split_ifs with h1 h2 h2
              · exact absurd (Subtype.ext (h1.trans h2.symm)) h12.ne
              · exact Or.inr (Or.inl ⟨rfl, h1 ▸ h12⟩)
              · exact Or.inr (Or.inr ⟨rfl, h2 ▸ h12⟩)
              · exact Or.inl h12
          exact hstep.trans ihq
      have hmx : mapV ⟨x.1.1, hx_mem⟩ = x := Subtype.ext (Subtype.ext (by simp [mapV, x.1.2]))
      have hmy : mapV ⟨y.1.1, hy_mem⟩ = y := Subtype.ext (Subtype.ext (by simp [mapV, y.1.2]))
      rw [← hmx, ← hmy]
      exact hwalk_lift p
    · intro w₁ w₂ hne
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact Finset.disjoint_left.mp (hdisj w₁ w₂ hne)
        (Finset.mem_filter.mp hu1).2 (Finset.mem_filter.mp hu2).2
    · intro w₁ w₂ hadj
      obtain ⟨u, hu, v, hv, huv⟩ := hedge w₁ w₂ hadj
      have hne_w : w₁ ≠ w₂ := hadj.ne
      by_cases hub : u = b'
      · have hw1 : w₁ = w₀ := by
          by_contra h; exact Finset.disjoint_left.mp (hdisj w₀ w₁ (Ne.symm h)) hb' (hub ▸ hu)
        have hvb : v ≠ b' := fun h =>
          Finset.disjoint_left.mp (hdisj w₁ w₂ hne_w) (hub ▸ hu) (h ▸ hv)
        have hva : v ≠ a' := fun h =>
          Finset.disjoint_left.mp (hdisj w₀ w₂ (hw1 ▸ hne_w)) ha' (h ▸ hv)
        refine ⟨⟨a', hab'_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw1 ▸ ha'⟩,
          ⟨v, hvb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
        exact contractEdgeGraph_adj.mpr ⟨fun h => hva (congrArg Subtype.val h).symm,
          Or.inr (Or.inl ⟨rfl, hub ▸ huv⟩)⟩
      · by_cases hvb : v = b'
        · have hw2 : w₂ = w₀ := by
            by_contra h; exact Finset.disjoint_left.mp (hdisj w₀ w₂ (Ne.symm h)) hb' (hvb ▸ hv)
          have hua : u ≠ a' := fun h =>
            Finset.disjoint_left.mp (hdisj w₁ w₀ (hw2 ▸ hne_w)) (h ▸ hu) ha'
          refine ⟨⟨u, hub⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
            ⟨a', hab'_ne⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw2 ▸ ha'⟩, ?_⟩
          exact contractEdgeGraph_adj.mpr ⟨fun h => hua (congrArg Subtype.val h),
            Or.inr (Or.inr ⟨rfl, hvb ▸ huv⟩)⟩
        · refine ⟨⟨u, hub⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩,
            ⟨v, hvb⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, ?_⟩
          exact contractEdgeGraph_adj.mpr ⟨fun h => huv.ne (congrArg Subtype.val h), Or.inl huv⟩

end MinorClosure


end Papers.arxiv_2507_04960
