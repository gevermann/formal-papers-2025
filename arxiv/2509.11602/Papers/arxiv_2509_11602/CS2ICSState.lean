module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soichiro Migita, Kyotaro Uehata, Tomohiro
   I, "On the Smallest Size of Internal Collage Systems", arXiv:2509.11602,
   https://arxiv.org/abs/2509.11602. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11602.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Conversion State and Auxiliary Lemmas for Collage-System-to-ICS Conversion

This module defines the intermediate state, post-order reachability propagation, fuel-bounded
evaluator, bucket potential functions, loop invariant `ConvInv`, and rank bucket-sorting
used in `Papers.arxiv_2509_11602.CS2ICSSteps` and `Papers.arxiv_2509_11602.CS2ICS` to prove
Theorem `theo:cs2ics` (`main.tex:295-365`) and Theorem `theo:ics_size` (`main.tex:369-371`).

## Main definitions

* `Papers.arxiv_2509_11602.CS2ICSResult`: packaged output of the conversion algorithm.
* `Papers.arxiv_2509_11602.ConvState`: intermediate state during the top-down pass.
* `Papers.arxiv_2509_11602.ConvInv`: size, time, semantic, and reachability loop invariant.
* `Papers.arxiv_2509_11602.sortedAliveIds`: rank-sorted list of surviving node identifiers.
-/

public section

namespace Papers.arxiv_2509_11602

section StringDecomp

variable {α : Type*}

/-- Decomposition of a truncation of `w^r` spanning exactly two consecutive copies of `w`. -/
theorem slice_repeatStr_two_blocks {w : List α} {r qb b e : ℕ}
    (hw : 0 < w.length) (hqb : qb = b / w.length) (hqe : (e - 1) / w.length = qb + 1)
    (hbe : b < e) (he : e ≤ r * w.length) :
    let L := w.length
    slice (repeatStr w r) b e =
      slice w (b - qb * L) L ++ slice w 0 (e - (qb + 1) * L) := by
  dsimp only
  set L := w.length
  have h1 : qb * L ≤ b := by rw [hqb]; exact Nat.div_mul_le_self b L
  have h2 : b < (qb + 1) * L := by
    have hlt : b < (b / L + 1) * L := by
      have := Nat.div_add_mod b L; have := Nat.mod_lt b hw; nlinarith
    rwa [← hqb] at hlt
  have h3 : (qb + 1) * L < e := by
    have hle : (qb + 1) * L ≤ e - 1 := by rw [← hqe]; exact Nat.div_mul_le_self (e - 1) L
    omega
  have h4 : e ≤ (qb + 2) * L := by
    have hlt : e - 1 < ((e - 1) / L + 1) * L := by
      have := Nat.div_add_mod (e - 1) L; have := Nat.mod_lt (e - 1) hw; nlinarith
    rw [hqe] at hlt
    have hadd : (qb + 1 + 1) * L = (qb + 2) * L := by rfl
    rw [hadd] at hlt
    omega
  have hqb1_lt : qb + 1 < r := by nlinarith
  have hqb_lt : qb < r := by omega
  rw [← slice_append_slice (b := (qb + 1) * L) (by omega) (by omega)]
  rw [slice_repeatStr_single hqb_lt h1 le_rfl, slice_repeatStr_single hqb1_lt le_rfl h4]
  have hsub1 : (qb + 1) * L - qb * L = L := by
    rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
  have hsub2 : (qb + 1) * L - (qb + 1) * L = 0 := Nat.sub_self _
  rw [hsub1, hsub2]

/-- Decomposition of a truncation of `w^r` spanning at least three copies of `w` into an optional
suffix of `w`, a positive power `w^{r'}` (`r' ≥ 1`, and `r' ≥ 3` if both ends align), and an
optional prefix of `w`. -/
theorem slice_repeatStr_case2 {w : List α} {r b e : ℕ}
    (hw : 0 < w.length) (hbe : b < e) (he : e ≤ r * w.length)
    (hspan : b / w.length + 2 ≤ (e - 1) / w.length) :
    let L := w.length
    let rb := b % L
    let re := e % L
    let c₁ := if rb = 0 then b / L else b / L + 1
    let c₂ := e / L
    1 ≤ c₂ - c₁ ∧
    (rb = 0 → re = 0 → 3 ≤ c₂ - c₁) ∧
    slice (repeatStr w r) b e =
      (if rb = 0 then [] else slice w rb L) ++
      repeatStr w (c₂ - c₁) ++
      (if re = 0 then [] else slice w 0 re) := by
  dsimp only
  set L := w.length
  set qb := b / L
  set rb := b % L
  set c₁ := if rb = 0 then qb else qb + 1
  set c₂ := e / L
  set re := e % L
  have hb_eq : L * qb + rb = b := Nat.div_add_mod b L
  have hrb_lt : rb < L := Nat.mod_lt b hw
  have he_eq : L * c₂ + re = e := Nat.div_add_mod e L
  have hre_lt : re < L := Nat.mod_lt e hw
  have hqe_le : (e - 1) / L ≤ c₂ := Nat.div_le_div_right (Nat.sub_le e 1)
  have hc₁_le : c₁ ≤ qb + 1 := by by_cases h : rb = 0 <;> simp [c₁, h]
  have hc₂_ge : qb + 2 ≤ c₂ := le_trans hspan hqe_le
  have hr'_pos : 1 ≤ c₂ - c₁ := by omega
  have hc₂_le_r : c₂ ≤ r := Nat.le_of_mul_le_mul_left (by nlinarith) hw
  have hboth_zero : rb = 0 → re = 0 → 3 ≤ c₂ - c₁ := by
    intro hrb0 hre0
    have hc₁_eq : c₁ = qb := by simp [c₁, hrb0]
    have he_mul : e = c₂ * L := by nlinarith
    have hc₂_pos : 1 ≤ c₂ := by omega
    have he1 : e - 1 = L * (c₂ - 1) + (L - 1) := by
      have : c₂ * L = L * (c₂ - 1) + L := by
        calc c₂ * L = (c₂ - 1 + 1) * L := by rw [Nat.sub_add_cancel hc₂_pos]
          _ = (c₂ - 1) * L + L := by rw [Nat.add_mul, Nat.one_mul]
          _ = L * (c₂ - 1) + L := by rw [Nat.mul_comm]
      omega
    have hqe_eq : (e - 1) / L = c₂ - 1 := by
      rw [he1, Nat.mul_add_div hw, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    omega
  refine ⟨hr'_pos, hboth_zero, ?_⟩
  have hb_le_c₁ : b ≤ c₁ * L := by
    by_cases h : rb = 0 <;> simp only [c₁, h, ↓reduceIte] <;> nlinarith
  have hc₁_le_c₂ : c₁ * L ≤ c₂ * L := Nat.mul_le_mul_right L (by omega)
  have hc₂_le_e : c₂ * L ≤ e := by nlinarith
  rw [← slice_append_slice hb_le_c₁ (le_trans hc₁_le_c₂ hc₂_le_e)]
  rw [← slice_append_slice hc₁_le_c₂ hc₂_le_e, ← List.append_assoc]
  rw [slice_repeatStr_block_range (by omega) hc₂_le_r]
  congr 1
  · congr 1
    by_cases hrb0 : rb = 0
    · simp only [hrb0, ↓reduceIte]
      have hbc₁ : b = c₁ * L := by simp only [c₁, hrb0, ↓reduceIte]; nlinarith
      rw [hbc₁, slice_self]
    · simp only [hrb0, ↓reduceIte]
      have hc₁_eq : c₁ = qb + 1 := by simp [c₁, hrb0]
      rw [hc₁_eq, slice_repeatStr_single (by omega) (by nlinarith) le_rfl]
      have hsub1 : b - qb * L = rb := by
        rw [← hb_eq, Nat.mul_comm L qb, Nat.add_sub_cancel_left]
      have hsub2 : (qb + 1) * L - qb * L = L := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
      rw [hsub1, hsub2]
  · by_cases hre0 : re = 0
    · simp only [hre0, ↓reduceIte]
      have hec₂ : e = c₂ * L := by nlinarith
      rw [hec₂, slice_self]
    · simp only [hre0, ↓reduceIte]
      have hre_pos : 0 < re := Nat.pos_of_ne_zero hre0
      have hc₂_lt : c₂ < r := by
        have hlt : L * c₂ < L * r := by nlinarith
        exact Nat.lt_of_mul_lt_mul_left hlt
      rw [slice_repeatStr_single hc₂_lt le_rfl (by nlinarith)]
      have hsub1 : c₂ * L - c₂ * L = 0 := Nat.sub_self _
      have hsub2 : e - c₂ * L = re := by
        rw [← he_eq, Nat.mul_comm L c₂, Nat.add_sub_cancel_left]
      rw [hsub1, hsub2]

end StringDecomp

section ConversionState

variable {α : Type*}

/-- Result of converting a collage system to an internal collage system: the output system and
the exact count of elementary operations performed by the algorithm. -/
structure CS2ICSResult (α : Type*) where
  /-- The resulting internal collage system. -/
  system : CollageSystem α
  /-- Number of elementary RAM operations executed during conversion. -/
  steps : ℕ

/-- Intermediate conversion state for the top-down algorithm of Theorem `theo:cs2ics`. -/
structure ConvState (α : Type*) (m : ℕ) where
  /-- Next fresh node identifier (`≥ m`). -/
  nextId : ℕ
  /-- Current rule for each node identifier. -/
  rule : ℕ → CollageRule α
  /-- Strict topological rank (`< 4 * m`) of each node. -/
  rank : ℕ → ℕ
  /-- Precomputed expansion length of each node. -/
  len : ℕ → ℕ
  /-- Liveness flag (`false` for deleted unreachable original nonterminals). -/
  alive : ℕ → Bool
  /-- Reachability flag on original nonterminals `0, …, m - 1`. -/
  reach : ℕ → Bool
  /-- Active truncation rules currently targeting each original nonterminal. -/
  buckets : Fin m → List ℕ
  /-- Cumulative elementary operation count. -/
  steps : ℕ

/-- Pointwise function update on `ℕ`. -/
def updateFn {β : Type*} (f : ℕ → β) (k : ℕ) (v : β) : ℕ → β :=
  fun i => if i = k then v else f i

@[simp] theorem updateFn_self {β : Type*} (f : ℕ → β) (k : ℕ) (v : β) :
    updateFn f k v k = v := by simp [updateFn]

@[simp] theorem updateFn_of_ne {β : Type*} (f : ℕ → β) {k i : ℕ} (h : i ≠ k) (v : β) :
    updateFn f k v i = f i := by simp [updateFn, h]

/-- Push node `q` into bucket `y`. -/
def pushBucket {m : ℕ} (buckets : Fin m → List ℕ) (y : Fin m) (q : ℕ) :
    Fin m → List ℕ :=
  fun z => if z = y then q :: buckets z else buckets z

@[simp] theorem pushBucket_self {m : ℕ} (buckets : Fin m → List ℕ) (y : Fin m) (q : ℕ) :
    pushBucket buckets y q y = q :: buckets y := by simp [pushBucket]

@[simp] theorem pushBucket_of_ne {m : ℕ} (buckets : Fin m → List ℕ) {y z : Fin m}
    (h : z ≠ y) (q : ℕ) :
    pushBucket buckets y q z = buckets z := by simp [pushBucket, h]

/-- Clear bucket `x`. -/
def clearBucket {m : ℕ} (buckets : Fin m → List ℕ) (x : Fin m) : Fin m → List ℕ :=
  fun z => if z = x then [] else buckets z

@[simp] theorem clearBucket_self {m : ℕ} (buckets : Fin m → List ℕ) (x : Fin m) :
    clearBucket buckets x x = [] := by simp [clearBucket]

@[simp] theorem clearBucket_of_ne {m : ℕ} (buckets : Fin m → List ℕ) {x z : Fin m}
    (h : z ≠ x) :
    clearBucket buckets x z = buckets z := by simp [clearBucket, h]

/-- Post-order DFS marking original nonterminal `x` and all of its non-truncation descendants in
`G` as reachable, charging `O(1)` per newly marked nonterminal. -/
def markReachableAux (G : CollageSystem α) :
    ℕ → (ℕ → Bool) → ℕ → (ℕ → Bool) × ℕ
  | x, reach, steps =>
    if hx : x < G.size then
      if reach x then
        (reach, steps + 1)
      else
        match G.rule ⟨x, hx⟩ with
        | .atomic _ => (updateFn reach x true, steps + 2)
        | .trunc _ _ _ => (updateFn reach x true, steps + 2)
        | .concat y z =>
            let p₁ := if y < x then markReachableAux G y reach steps else (reach, steps)
            let p₂ := if z < x then markReachableAux G z p₁.1 p₁.2 else p₁
            (updateFn p₂.1 x true, p₂.2 + 2)
        | .rep y _ =>
            let p₁ := if y < x then markReachableAux G y reach steps else (reach, steps)
            (updateFn p₁.1 x true, p₁.2 + 2)
    else (reach, steps + 1)

/-- Downward-closedness of a boolean reachability array under `G.NonTruncChild`. -/
def IsReachClosed (G : CollageSystem α) (reach : ℕ → Bool) : Prop :=
  ∀ u : Fin G.size, reach u.1 = true → ∀ v : Fin G.size, G.NonTruncChild u v → reach v.1 = true

/-- Number of currently unreachable original nonterminals in `[0, m)`. -/
def unreachCount (m : ℕ) (reach : ℕ → Bool) : ℕ :=
  ((Finset.range m).filter (fun u => !reach u)).card

theorem unreachCount_set_true {m x : ℕ} {reach : ℕ → Bool}
    (hx : x < m) (hxf : reach x = false) :
    unreachCount m (updateFn reach x true) + 1 = unreachCount m reach := by
  unfold unreachCount
  set S₁ := (Finset.range m).filter (fun u => !(updateFn reach x true u))
  set S₂ := (Finset.range m).filter (fun u => !reach u)
  have hmem : x ∈ S₂ := by simp [S₂, hx, hxf]
  have heq : S₁ = S₂.erase x := by
    ext u
    by_cases hux : u = x
    · subst hux; simp [S₁, S₂, updateFn]
    · simp [S₁, S₂, updateFn, hux]
  rw [heq, Finset.card_erase_add_one hmem]

theorem isReachClosed_trans {G : CollageSystem α} {reach : ℕ → Bool}
    (hcl : IsReachClosed G reach) {u v : Fin G.size}
    (hu : reach u.1 = true) (huv : Relation.ReflTransGen G.NonTruncChild u v) :
    reach v.1 = true := by
  induction huv with
  | refl => exact hu
  | tail _ hstep ih => exact hcl _ ih _ hstep

theorem markReachableAux_spec (G : CollageSystem α) (x : ℕ) (reach : ℕ → Bool)
    (steps : ℕ) (hcl : IsReachClosed G reach) :
    let res := markReachableAux G x reach steps
    (∀ u, reach u = true → res.1 u = true) ∧
    (∀ u, res.1 u = true →
      reach u = true ∨ ∃ hx : x < G.size, ∃ hu : u < G.size,
        Relation.ReflTransGen G.NonTruncChild ⟨x, hx⟩ ⟨u, hu⟩) ∧
    (∀ _ : x < G.size, res.1 x = true) ∧
    IsReachClosed G res.1 ∧
    res.2 + 5 * unreachCount G.size res.1 ≤ steps + 5 * unreachCount G.size reach + 1 := by
  induction x using Nat.strong_induction_on generalizing reach steps with
  | _ x ih =>
    dsimp only
    by_cases hx : x < G.size
    · by_cases hrx : reach x = true
      · have hstep : markReachableAux G x reach steps = (reach, steps + 1) := by
          rw [markReachableAux]; simp only [hx, ↓reduceDIte, hrx, ↓reduceIte]
        rw [hstep]; dsimp only
        exact ⟨fun _ hu => hu, fun _ hu => Or.inl hu, fun _ => hrx, hcl, by omega⟩
      · have hrxf : reach x = false := Bool.eq_false_iff.mpr hrx
        have hac := G.acyclic ⟨x, hx⟩
        cases hr : G.rule ⟨x, hx⟩ with
        | atomic a =>
          have hunr := unreachCount_set_true hx hrxf
          have hstep : markReachableAux G x reach steps = (updateFn reach x true, steps + 2) := by
            rw [markReachableAux]
            simp only [hx, ↓reduceDIte, hrxf, Bool.false_eq_true, ↓reduceIte, hr]
          rw [hstep]; dsimp only
          refine ⟨fun u hu => by by_cases h : u = x <;> simp [updateFn, h, hu], ?_,
            fun _ => by simp [updateFn], ?_, by omega⟩
          · intro u hu
            by_cases h : u = x
            · subst h; exact Or.inr ⟨hx, hx, .refl⟩
            · simp only [updateFn, h, ↓reduceIte] at hu; exact Or.inl hu
          · intro u hu v huv
            by_cases h : u.1 = x
            · have hueq : u = ⟨x, hx⟩ := Fin.ext h
              have hru : G.rule u = .atomic a := by rw [hueq, hr]
              exact False.elim ((G.nonTruncChild_atomic_iff hru) huv)
            · simp only [updateFn, h, ↓reduceIte] at hu
              have hv := hcl u hu v huv
              by_cases hvx : v.1 = x <;> simp [updateFn, hvx, hv]
        | trunc y b e =>
          have hunr := unreachCount_set_true hx hrxf
          have hstep : markReachableAux G x reach steps = (updateFn reach x true, steps + 2) := by
            rw [markReachableAux]
            simp only [hx, ↓reduceDIte, hrxf, Bool.false_eq_true, ↓reduceIte, hr]
          rw [hstep]; dsimp only
          refine ⟨fun u hu => by by_cases h : u = x <;> simp [updateFn, h, hu], ?_,
            fun _ => by simp [updateFn], ?_, by omega⟩
          · intro u hu
            by_cases h : u = x
            · subst h; exact Or.inr ⟨hx, hx, .refl⟩
            · simp only [updateFn, h, ↓reduceIte] at hu; exact Or.inl hu
          · intro u hu v huv
            by_cases h : u.1 = x
            · have hueq : u = ⟨x, hx⟩ := Fin.ext h
              have hru : G.rule u = .trunc y b e := by rw [hueq, hr]
              exact False.elim ((G.nonTruncChild_trunc_iff hru) huv)
            · simp only [updateFn, h, ↓reduceIte] at hu
              have hv := hcl u hu v huv
              by_cases hvx : v.1 = x <;> simp [updateFn, hvx, hv]
        | rep y r =>
          rw [hr] at hac
          have hyx : y < x := hac.1
          have hy_lt : y < G.size := lt_trans hyx hx
          obtain ⟨hmono₁, honly₁, hself₁, hcl₁, hpot₁⟩ := ih y hyx reach steps hcl
          set p₁ := markReachableAux G y reach steps
          have hpx_false : p₁.1 x = false := by
            by_contra hne
            have hpt : p₁.1 x = true := by cases h : p₁.1 x <;> simp_all
            rcases honly₁ x hpt with hrx' | ⟨_, _, hreach⟩
            · exact hrx hrx'
            · have hle : x ≤ y := G.reflTransGen_nonTruncChild_le hreach
              omega
          have hunr := unreachCount_set_true hx hpx_false
          have hstep : markReachableAux G x reach steps = (updateFn p₁.1 x true, p₁.2 + 2) := by
            rw [markReachableAux]
            simp only [hx, ↓reduceDIte, hrxf, Bool.false_eq_true, ↓reduceIte, hr, hyx, p₁]
          rw [hstep]; dsimp only
          refine ⟨fun u hu => by by_cases h : u = x <;> simp [updateFn, h, hmono₁ u hu], ?_,
            fun _ => by simp [updateFn], ?_, by omega⟩
          · intro u hu
            by_cases h : u = x
            · subst h; exact Or.inr ⟨hx, hx, .refl⟩
            · simp only [updateFn, h, ↓reduceIte] at hu
              rcases honly₁ u hu with hru | ⟨_, hu_lt, hreach⟩
              · exact Or.inl hru
              · exact Or.inr ⟨hx, hu_lt,
                  .head ((G.nonTruncChild_rep_iff hr).mpr rfl) hreach⟩
          · intro u hu v huv
            by_cases h : u.1 = x
            · have hueq : u = ⟨x, hx⟩ := Fin.ext h
              have hru : G.rule u = .rep y r := by rw [hueq, hr]
              have hv_eq : v.1 = y := (G.nonTruncChild_rep_iff hru).mp huv
              have hv_true : p₁.1 v.1 = true := by rw [hv_eq]; exact hself₁ hy_lt
              by_cases hvx : v.1 = x <;> simp [updateFn, hvx, hv_true]
            · simp only [updateFn, h, ↓reduceIte] at hu
              have hv := hcl₁ u hu v huv
              by_cases hvx : v.1 = x <;> simp [updateFn, hvx, hv]
        | concat y z =>
          rw [hr] at hac
          have hyx : y < x := hac.1
          have hzx : z < x := hac.2
          have hy_lt : y < G.size := lt_trans hyx hx
          have hz_lt : z < G.size := lt_trans hzx hx
          obtain ⟨hmono₁, honly₁, hself₁, hcl₁, hpot₁⟩ := ih y hyx reach steps hcl
          set p₁ := markReachableAux G y reach steps
          obtain ⟨hmono₂, honly₂, hself₂, hcl₂, hpot₂⟩ := ih z hzx p₁.1 p₁.2 hcl₁
          set p₂ := markReachableAux G z p₁.1 p₁.2
          have hpx_false : p₂.1 x = false := by
            by_contra hne
            have hpt : p₂.1 x = true := by cases h : p₂.1 x <;> simp_all
            rcases honly₂ x hpt with hp1t | ⟨_, _, hreach⟩
            · rcases honly₁ x hp1t with hrx' | ⟨_, _, hreach'⟩
              · exact hrx hrx'
              · have hle : x ≤ y := G.reflTransGen_nonTruncChild_le hreach'
                omega
            · have hle : x ≤ z := G.reflTransGen_nonTruncChild_le hreach
              omega
          have hunr := unreachCount_set_true hx hpx_false
          have hstep : markReachableAux G x reach steps = (updateFn p₂.1 x true, p₂.2 + 2) := by
            rw [markReachableAux]
            simp only [hx, ↓reduceDIte, hrxf, Bool.false_eq_true, ↓reduceIte, hr, hyx, hzx, p₁, p₂]
          rw [hstep]; dsimp only
          refine ⟨fun u hu => by by_cases h : u = x <;> simp [updateFn, h, hmono₂ u (hmono₁ u hu)],
            ?_, fun _ => by simp [updateFn], ?_, by omega⟩
          · intro u hu
            by_cases h : u = x
            · subst h; exact Or.inr ⟨hx, hx, .refl⟩
            · simp only [updateFn, h, ↓reduceIte] at hu
              rcases honly₂ u hu with hp1t | ⟨_, hu_lt, hreach⟩
              · rcases honly₁ u hp1t with hru | ⟨_, hu_lt, hreach'⟩
                · exact Or.inl hru
                · exact Or.inr ⟨hx, hu_lt,
                    .head ((G.nonTruncChild_concat_iff hr).mpr (Or.inl rfl)) hreach'⟩
              · exact Or.inr ⟨hx, hu_lt,
                  .head ((G.nonTruncChild_concat_iff hr).mpr (Or.inr rfl)) hreach⟩
          · intro u hu v huv
            by_cases h : u.1 = x
            · have hueq : u = ⟨x, hx⟩ := Fin.ext h
              have hru : G.rule u = .concat y z := by rw [hueq, hr]
              rcases (G.nonTruncChild_concat_iff hru).mp huv with hvy | hvz
              · have hv_true : p₂.1 v.1 = true := by
                  rw [hvy]; exact hmono₂ y (hself₁ hy_lt)
                by_cases hvx : v.1 = x <;> simp [updateFn, hvx, hv_true]
              · have hv_true : p₂.1 v.1 = true := by rw [hvz]; exact hself₂ hz_lt
                by_cases hvx : v.1 = x <;> simp [updateFn, hvx, hv_true]
            · simp only [updateFn, h, ↓reduceIte] at hu
              have hv := hcl₂ u hu v huv
              by_cases hvx : v.1 = x <;> simp [updateFn, hvx, hv]
    · have hstep : markReachableAux G x reach steps = (reach, steps + 1) := by
        rw [markReachableAux]; simp only [hx, ↓reduceDIte]
      rw [hstep]; dsimp only
      exact ⟨fun _ hu => hu, fun _ hu => Or.inl hu, fun hx' => False.elim (hx hx'), hcl, by omega⟩

/-- Fuel-bounded string evaluator for intermediate conversion states. -/
@[expose] def evalWithFuel (rule : ℕ → CollageRule α) : ℕ → ℕ → List α
  | 0, _ => []
  | fuel + 1, id =>
      match rule id with
      | .atomic a => [a]
      | .concat y z => evalWithFuel rule fuel y ++ evalWithFuel rule fuel z
      | .rep y r => repeatStr (evalWithFuel rule fuel y) r
      | .trunc y b e => slice (evalWithFuel rule fuel y) b e

/-- Well-formedness of a node `id` in `st`: referenced children are alive, strictly lower rank,
with matching lengths and valid truncation/repetition bounds. -/
def NodeWF {m : ℕ} (st : ConvState α m) (id : ℕ) : Prop :=
  match st.rule id with
  | .atomic _ => st.len id = 1
  | .concat y z =>
      y < st.nextId ∧ z < st.nextId ∧ st.alive y = true ∧ st.alive z = true ∧
      st.rank y < st.rank id ∧ st.rank z < st.rank id ∧
      st.len id = st.len y + st.len z
  | .rep y r =>
      y < st.nextId ∧ st.alive y = true ∧ st.rank y < st.rank id ∧
      3 ≤ r ∧ st.len id = r * st.len y
  | .trunc y b e =>
      y < st.nextId ∧ st.alive y = true ∧ st.rank y < st.rank id ∧
      b < e ∧ e ≤ st.len y ∧ st.len id = e - b

theorem evalWithFuel_indep {m : ℕ} {st : ConvState α m}
    (hwf : ∀ id < st.nextId, st.alive id = true → NodeWF st id) :
    ∀ (f₁ f₂ id : ℕ), id < st.nextId → st.alive id = true →
      st.rank id < f₁ → st.rank id < f₂ →
      evalWithFuel st.rule f₁ id = evalWithFuel st.rule f₂ id := by
  intro f₁
  induction f₁ with
  | zero => intro _ _ _ _ h1 _; omega
  | succ f₁ ih =>
    intro f₂ id hid hal h1 h2
    cases f₂ with
    | zero => omega
    | succ f₂ =>
      have hn := hwf id hid hal
      unfold NodeWF at hn
      simp only [evalWithFuel]
      cases hr : st.rule id with
      | atomic a => rfl
      | concat y z =>
        rw [hr] at hn; dsimp only
        rw [ih f₂ y hn.1 hn.2.2.1 (by omega) (by omega),
            ih f₂ z hn.2.1 hn.2.2.2.1 (by omega) (by omega)]
      | rep y r =>
        rw [hr] at hn; dsimp only
        rw [ih f₂ y hn.1 hn.2.1 (by omega) (by omega)]
      | trunc y b e =>
        rw [hr] at hn; dsimp only
        rw [ih f₂ y hn.1 hn.2.1 (by omega) (by omega)]

theorem length_evalWithFuel {m : ℕ} {st : ConvState α m}
    (hwf : ∀ id < st.nextId, st.alive id = true → NodeWF st id) :
    ∀ (f id : ℕ), id < st.nextId → st.alive id = true → st.rank id < f →
      (evalWithFuel st.rule f id).length = st.len id := by
  intro f
  induction f with
  | zero => intro _ _ _ h; omega
  | succ f ih =>
    intro id hid hal hf
    have hn := hwf id hid hal
    unfold NodeWF at hn
    simp only [evalWithFuel]
    cases hr : st.rule id with
    | atomic a => rw [hr] at hn; simp [hn]
    | concat y z =>
      rw [hr] at hn; dsimp only
      rw [List.length_append, ih y hn.1 hn.2.2.1 (by omega),
        ih z hn.2.1 hn.2.2.2.1 (by omega), hn.2.2.2.2.2.2]
    | rep y r =>
      rw [hr] at hn; dsimp only
      rw [length_repeatStr, ih y hn.1 hn.2.1 (by omega), hn.2.2.2.2]
    | trunc y b e =>
      rw [hr] at hn; dsimp only
      rw [length_slice (by rw [ih y hn.1 hn.2.1 (by omega)]; exact hn.2.2.2.2.1), hn.2.2.2.2.2]

theorem evalWithFuel_eq_of_agree_lt {m : ℕ} {st₁ st₂ : ConvState α m} {R : ℕ}
    (hwf₁ : ∀ id < st₁.nextId, st₁.alive id = true → NodeWF st₁ id)
    (hagree : ∀ id < st₁.nextId, st₁.alive id = true → st₁.rank id < R →
      st₂.rule id = st₁.rule id) :
    ∀ (f id : ℕ), id < st₁.nextId → st₁.alive id = true →
      st₁.rank id < f → st₁.rank id < R →
      evalWithFuel st₂.rule f id = evalWithFuel st₁.rule f id := by
  intro f
  induction f with
  | zero => intro _ _ _ h _; omega
  | succ f ih =>
    intro id hid hal hf hR
    have hn := hwf₁ id hid hal
    unfold NodeWF at hn
    simp only [evalWithFuel, hagree id hid hal hR]
    cases hr : st₁.rule id with
    | atomic a => rfl
    | concat y z =>
      rw [hr] at hn; dsimp only
      rw [ih y hn.1 hn.2.2.1 (by omega) (by omega),
          ih z hn.2.1 hn.2.2.2.1 (by omega) (by omega)]
    | rep y r =>
      rw [hr] at hn; dsimp only
      rw [ih y hn.1 hn.2.1 (by omega) (by omega)]
    | trunc y b e =>
      rw [hr] at hn; dsimp only
      rw [ih y hn.1 hn.2.1 (by omega) (by omega)]

/-- Direct non-truncation edge between alive nodes in `ConvState`. -/
def StateNonTruncEdge {m : ℕ} (st : ConvState α m) (u v : ℕ) : Prop :=
  u < st.nextId ∧ v < st.nextId ∧ st.alive u = true ∧ st.alive v = true ∧
    match st.rule u with
    | .concat y z => v = y ∨ v = z
    | .rep y _ => v = y
    | _ => False

/-- Non-truncation reachability from `startId` in `ConvState`. -/
def StateReach {m : ℕ} (startId : ℕ) (st : ConvState α m) (u : ℕ) : Prop :=
  Relation.ReflTransGen (StateNonTruncEdge st) startId u

theorem stateReach_mono {m : ℕ} {startId : ℕ} {st₁ st₂ : ConvState α m}
    (hstep : ∀ u v, StateNonTruncEdge st₁ u v → StateNonTruncEdge st₂ u v)
    {u : ℕ} (hu : StateReach startId st₁ u) : StateReach startId st₂ u := by
  induction hu with
  | refl => exact .refl
  | tail _ he ih => exact .tail ih (hstep _ _ he)

/-- Total active truncation rules queued in buckets `< t`. -/
def activeCount {m : ℕ} (t : ℕ) (buckets : Fin m → List ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < t), (buckets i).length

/-- Remaining-distance potential `∑_{i < t} (i + 1) * |buckets i|` for quadratic time analysis. -/
def distPot {m : ℕ} (t : ℕ) (buckets : Fin m → List ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.1 < t), (i.1 + 1) * (buckets i).length

/-- Number of unprocessed non-truncation original nonterminals `< t`. -/
def remNonTrunc (G : CollageSystem α) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin G.size => i.1 < t ∧ !(G.rule i).isTrunc)).card

/-- Number of unprocessed truncation original nonterminals `< t`. -/
def remTrunc (G : CollageSystem α) (t : ℕ) : ℕ :=
  (Finset.univ.filter (fun i : Fin G.size => i.1 < t ∧ (G.rule i).isTrunc)).card

private theorem filter_lt_succ {m x : ℕ} (hx : x < m) :
    Finset.univ.filter (fun i : Fin m => i.1 < x + 1) =
      insert ⟨x, hx⟩ (Finset.univ.filter (fun i : Fin m => i.1 < x)) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

theorem activeCount_succ {m x : ℕ} (hx : x < m) (buckets : Fin m → List ℕ) :
    activeCount (x + 1) buckets = (buckets ⟨x, hx⟩).length + activeCount x buckets := by
  unfold activeCount
  rw [filter_lt_succ hx, Finset.sum_insert (by simp)]

theorem distPot_succ {m x : ℕ} (hx : x < m) (buckets : Fin m → List ℕ) :
    distPot (x + 1) buckets = (x + 1) * (buckets ⟨x, hx⟩).length + distPot x buckets := by
  unfold distPot
  rw [filter_lt_succ hx, Finset.sum_insert (by simp)]

theorem activeCount_clear_self {m x : ℕ} (hx : x < m) (buckets : Fin m → List ℕ) :
    activeCount x (clearBucket buckets ⟨x, hx⟩) = activeCount x buckets := by
  unfold activeCount
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hilt : i.1 < x := (Finset.mem_filter.mp hi).2
  have hne : i ≠ ⟨x, hx⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [clearBucket, hne]

theorem distPot_clear_self {m x : ℕ} (hx : x < m) (buckets : Fin m → List ℕ) :
    distPot x (clearBucket buckets ⟨x, hx⟩) = distPot x buckets := by
  unfold distPot
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hilt : i.1 < x := (Finset.mem_filter.mp hi).2
  have hne : i ≠ ⟨x, hx⟩ := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [clearBucket, hne]

theorem activeCount_push {m t : ℕ} {y : Fin m} (hy : y.1 < t)
    (buckets : Fin m → List ℕ) (q : ℕ) :
    activeCount t (pushBucket buckets y q) = activeCount t buckets + 1 := by
  unfold activeCount
  set S := Finset.univ.filter (fun i : Fin m => i.1 < t)
  have hymem : y ∈ S := by simp [S, hy]
  rw [← Finset.add_sum_erase _ _ hymem,
    ← Finset.add_sum_erase _ (fun i => (buckets i).length) hymem]
  have h1 : (pushBucket buckets y q y).length = (buckets y).length + 1 := by simp [pushBucket]
  have h2 : ∑ i ∈ S.erase y, (pushBucket buckets y q i).length =
      ∑ i ∈ S.erase y, (buckets i).length := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp [pushBucket, (Finset.mem_erase.mp hi).1]
  rw [h1, h2]; omega

theorem distPot_push {m t : ℕ} {y : Fin m} (hy : y.1 < t)
    (buckets : Fin m → List ℕ) (q : ℕ) :
    distPot t (pushBucket buckets y q) = distPot t buckets + (y.1 + 1) := by
  unfold distPot
  set S := Finset.univ.filter (fun i : Fin m => i.1 < t)
  have hymem : y ∈ S := by simp [S, hy]
  rw [← Finset.add_sum_erase _ _ hymem,
    ← Finset.add_sum_erase _ (fun i => (i.1 + 1) * (buckets i).length) hymem]
  have h1 : (y.1 + 1) * (pushBucket buckets y q y).length =
      (y.1 + 1) * (buckets y).length + (y.1 + 1) := by
    simp only [pushBucket, ↓reduceIte, List.length_cons, Nat.mul_add, Nat.mul_one]
  have h2 : ∑ i ∈ S.erase y, (i.1 + 1) * (pushBucket buckets y q i).length =
      ∑ i ∈ S.erase y, (i.1 + 1) * (buckets i).length := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp [pushBucket, (Finset.mem_erase.mp hi).1]
  rw [h1, h2]; omega

theorem remTrunc_succ_of_trunc (G : CollageSystem α) {x : ℕ} (hx : x < G.size)
    (htr : (G.rule ⟨x, hx⟩).isTrunc = true) :
    remTrunc G (x + 1) = remTrunc G x + 1 ∧ remNonTrunc G (x + 1) = remNonTrunc G x := by
  unfold remTrunc remNonTrunc
  have h1 : Finset.univ.filter (fun i : Fin G.size => i.1 < x + 1 ∧ (G.rule i).isTrunc = true) =
      insert ⟨x, hx⟩
        (Finset.univ.filter (fun i : Fin G.size => i.1 < x ∧ (G.rule i).isTrunc = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    constructor
    · rintro ⟨hlt, ht⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact Or.inr ⟨h, ht⟩
      · exact Or.inl h
    · rintro (h | ⟨h, ht⟩)
      · have hi : i = ⟨x, hx⟩ := Fin.ext h
        rw [hi]; exact ⟨Nat.lt_succ_self x, htr⟩
      · exact ⟨Nat.lt_succ_of_lt h, ht⟩
  have h2 : Finset.univ.filter
        (fun i : Fin G.size => i.1 < x + 1 ∧ (!(G.rule i).isTrunc) = true) =
      Finset.univ.filter (fun i : Fin G.size => i.1 < x ∧ (!(G.rule i).isTrunc) = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, hnt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact ⟨h, hnt⟩
      · have hi : i = ⟨x, hx⟩ := Fin.ext h
        rw [hi, htr] at hnt; simp at hnt
    · rintro ⟨h, hnt⟩; exact ⟨Nat.lt_succ_of_lt h, hnt⟩
  rw [h1, Finset.card_insert_of_notMem (by simp), h2]
  exact ⟨rfl, rfl⟩

theorem remTrunc_succ_of_not_trunc (G : CollageSystem α) {x : ℕ} (hx : x < G.size)
    (htr : (G.rule ⟨x, hx⟩).isTrunc = false) :
    remTrunc G (x + 1) = remTrunc G x ∧ remNonTrunc G (x + 1) = remNonTrunc G x + 1 := by
  unfold remTrunc remNonTrunc
  have h1 : Finset.univ.filter (fun i : Fin G.size => i.1 < x + 1 ∧ (G.rule i).isTrunc = true) =
      Finset.univ.filter (fun i : Fin G.size => i.1 < x ∧ (G.rule i).isTrunc = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hlt, ht⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact ⟨h, ht⟩
      · have hi : i = ⟨x, hx⟩ := Fin.ext h
        rw [hi, htr] at ht; simp at ht
    · rintro ⟨h, ht⟩; exact ⟨Nat.lt_succ_of_lt h, ht⟩
  have h2 : Finset.univ.filter
        (fun i : Fin G.size => i.1 < x + 1 ∧ (!(G.rule i).isTrunc) = true) =
      insert ⟨x, hx⟩
        (Finset.univ.filter (fun i : Fin G.size => i.1 < x ∧ (!(G.rule i).isTrunc) = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    constructor
    · rintro ⟨hlt, hnt⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
      · exact Or.inr ⟨h, hnt⟩
      · exact Or.inl h
    · rintro (h | ⟨h, hnt⟩)
      · have hi : i = ⟨x, hx⟩ := Fin.ext h
        rw [hi]; exact ⟨Nat.lt_succ_self x, by simp [htr]⟩
      · exact ⟨Nat.lt_succ_of_lt h, hnt⟩
  rw [h1, h2, Finset.card_insert_of_notMem (by simp)]
  exact ⟨rfl, rfl⟩

/-- Master loop invariant of the top-down conversion algorithm at threshold `t ≤ G.size`. -/
structure ConvInv (G : CollageSystem α) (t : ℕ) (st : ConvState α G.size) : Prop where
  /-- Threshold bound `t ≤ m`. -/
  t_le : t ≤ G.size
  /-- Fresh node counter stays `≥ m`. -/
  nextId_ge : G.size ≤ st.nextId
  /-- Starting nonterminal remains alive. -/
  start_alive : st.alive G.start.1 = true
  /-- Original nonterminals retain rank `4 * x`. -/
  orig_rank : ∀ x : Fin G.size, st.rank x.1 = 4 * x.1
  /-- Original nonterminals retain their original expansion lengths. -/
  orig_len : ∀ x : Fin G.size, st.len x.1 = G.expandLen x
  /-- Unprocessed original nonterminals `< t` are alive with unchanged original rules. -/
  orig_unproc : ∀ x : Fin G.size, x.1 < t → st.alive x.1 = true ∧ st.rule x.1 = G.rule x
  /-- Every alive node has rank `< 4 * m`. -/
  rank_lt : ∀ id < st.nextId, st.alive id = true → st.rank id < 4 * G.size
  /-- Every processed alive node (`≥ t`) has rank `≥ 4 * t`. -/
  proc_rank : ∀ id < st.nextId, st.alive id = true → t ≤ id → 4 * t ≤ st.rank id
  /-- Every alive node is well-formed. -/
  wf : ∀ id < st.nextId, st.alive id = true → NodeWF st id
  /-- Starting nonterminal still expands to `G.expand G.start`. -/
  eval_start : evalWithFuel st.rule (4 * G.size) G.start.1 = G.expand G.start
  /-- Reachability array is closed under `G.NonTruncChild`. -/
  reach_closed : IsReachClosed G st.reach
  /-- On unprocessed nodes `< t`, `st.reach` matches current non-truncation reachability. -/
  reach_iff_unproc : ∀ x : Fin G.size, x.1 < t →
    (st.reach x.1 = true ↔ StateReach G.start.1 st x.1)
  /-- Every processed alive node (`≥ t`) is reachable without truncation rules. -/
  reach_proc : ∀ id < st.nextId, st.alive id = true → t ≤ id → StateReach G.start.1 st id
  /-- Bucket lists for unreachable `< t` have no duplicate node IDs. -/
  bucket_nodup : ∀ y : Fin G.size, y.1 < t → st.reach y.1 = false → (st.buckets y).Nodup
  /-- Exact characterization of bucket membership for unreachable `< t`. -/
  bucket_mem : ∀ (y : Fin G.size) (_ : y.1 < t), st.reach y.1 = false → ∀ (q : ℕ),
    q ∈ st.buckets y ↔
      q < st.nextId ∧ st.alive q = true ∧ t ≤ q ∧ ∃ b e, st.rule q = .trunc y.1 b e
  /-- Exact size potential yielding `st.nextId ≤ 9 * m - 4 * m_tr`. -/
  size_pot :
    st.nextId + 4 * activeCount t st.buckets + 8 * remNonTrunc G t + 4 * remTrunc G t ≤
      9 * G.size - 4 * G.numTrunc
  /-- Exact quadratic time potential yielding `st.steps = O(m^2)`. -/
  time_pot :
    st.steps + 20 * distPot t st.buckets + 5 * unreachCount G.size st.reach +
      44 * t * (G.size + 1) ≤
      44 * G.size * (G.size + 1) + 5 * G.size + 1

/-- Initial state before the top-down loop (`t = G.size`). -/
def initConvState (G : CollageSystem α) : ConvState α G.size :=
  let (reach₀, steps₀) := markReachableAux G G.start.1 (fun _ => false) 0
  { nextId := G.size
    rule := fun i =>
      if hi : i < G.size then G.rule ⟨i, hi⟩
      else .atomic ((G.expand G.start).head (G.expand_ne_nil G.start))
    rank := fun i => 4 * i
    len := fun i => if hi : i < G.size then G.expandLen ⟨i, hi⟩ else 0
    alive := fun i => decide (i < G.size)
    reach := reach₀
    buckets := fun _ => []
    steps := steps₀ }

theorem evalWithFuel_init (G : CollageSystem α) :
    ∀ (n : ℕ) (hn : n < G.size) (f : ℕ), 4 * n < f →
      evalWithFuel (initConvState G).rule f n = G.expand ⟨n, hn⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn f hf
    cases f with
    | zero => omega
    | succ f =>
      have hac := G.acyclic ⟨n, hn⟩
      have hrule : (initConvState G).rule n = G.rule ⟨n, hn⟩ := by simp [initConvState, hn]
      simp only [evalWithFuel, hrule]
      cases hr : G.rule ⟨n, hn⟩ with
      | atomic a => rw [G.expand_atomic hr]
      | concat y z =>
        rw [hr] at hac; dsimp only
        have hy : y < n := hac.1
        have hz : z < n := hac.2
        rw [G.expand_concat hr, ih y hy (lt_trans hy hn) f (by omega),
          ih z hz (lt_trans hz hn) f (by omega)]
      | rep y r =>
        rw [hr] at hac; dsimp only
        have hy : y < n := hac.1
        rw [G.expand_rep hr, ih y hy (lt_trans hy hn) f (by omega)]
      | trunc y b e =>
        rw [hr] at hac; dsimp only
        have hy : y < n := hac
        rw [G.expand_trunc hr, ih y hy (lt_trans hy hn) f (by omega)]

theorem initConvState_inv (G : CollageSystem α) :
    ConvInv G G.size (initConvState G) := by
  have hcl0 : IsReachClosed G (fun _ => false) := fun _ h => by simp at h
  obtain ⟨_, honly, hself, hcl, hpot⟩ := markReachableAux_spec G G.start.1 (fun _ => false) 0 hcl0
  have hunr0 : unreachCount G.size (fun _ => false) = G.size := by
    unfold unreachCount; simp
  have hrem_tr : remTrunc G G.size = G.numTrunc := by
    unfold remTrunc; rw [G.numTrunc_eq_card]
    congr 1; ext i; simp
  have hrem_ntr : remNonTrunc G G.size + remTrunc G G.size = G.size := by
    unfold remNonTrunc remTrunc
    set S₁ := Finset.univ.filter fun i : Fin G.size => i.1 < G.size ∧ !(G.rule i).isTrunc
    set S₂ := Finset.univ.filter fun i : Fin G.size => i.1 < G.size ∧ (G.rule i).isTrunc
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      simp [h2.2] at h1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : S₁ ∪ S₂ = Finset.univ := by
      ext i; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, i.2]
      cases (G.rule i).isTrunc <;> simp
    rw [hunion]; simp
  have htr_le : G.numTrunc ≤ G.size := by
    have := G.numAtomic_add_numTrunc_le; omega
  have hact0 : activeCount G.size (initConvState G).buckets = 0 := by
    unfold activeCount; simp [initConvState]
  have hdist0 : distPot G.size (initConvState G).buckets = 0 := by
    unfold distPot; simp [initConvState]
  have hedge : ∀ u v : Fin G.size,
      G.NonTruncChild u v ↔ StateNonTruncEdge (initConvState G) u.1 v.1 := by
    intro u v
    unfold StateNonTruncEdge
    simp only [initConvState, u.2, v.2, decide_true, ↓reduceDIte, true_and]
    cases hr : G.rule u with
    | atomic a => exact ⟨fun h => False.elim ((G.nonTruncChild_atomic_iff hr) h), False.elim⟩
    | concat y z => exact G.nonTruncChild_concat_iff hr
    | rep y r => exact G.nonTruncChild_rep_iff hr
    | trunc y b e => exact ⟨fun h => False.elim ((G.nonTruncChild_trunc_iff hr) h), False.elim⟩
  refine
    { t_le := le_rfl
      nextId_ge := le_rfl
      start_alive := by simp [initConvState, G.start.2]
      orig_rank := fun _ => rfl
      orig_len := fun x => by simp [initConvState, x.2]
      orig_unproc := fun x _ => by simp [initConvState, x.2]
      rank_lt := fun id hid _ => by
        have hlt : id < G.size := hid
        change 4 * id < 4 * G.size; omega
      proc_rank := fun id hid _ hge => by
        have hlt : id < G.size := hid; omega
      wf := fun id hid _ => by
        have hlt : id < G.size := hid
        have hac := G.acyclic ⟨id, hlt⟩
        unfold NodeWF
        simp only [initConvState, hlt, ↓reduceDIte]
        cases hr : G.rule ⟨id, hlt⟩ with
        | atomic a => exact G.expandLen_atomic hr
        | concat y z =>
          rw [hr] at hac
          have hy : y < id := hac.1
          have hz : z < id := hac.2
          have hy_s : y < G.size := lt_trans hy hlt
          have hz_s : z < G.size := lt_trans hz hlt
          simp only [hy_s, hz_s, decide_true, ↓reduceDIte, true_and]
          exact ⟨by omega, by omega, G.expandLen_concat hr⟩
        | rep y r =>
          rw [hr] at hac
          have hy : y < id := hac.1
          have hy_s : y < G.size := lt_trans hy hlt
          simp only [hy_s, decide_true, ↓reduceDIte, true_and]
          exact ⟨by omega, hac.2, G.expandLen_rep hr⟩
        | trunc y b e =>
          rw [hr] at hac
          have hy : y < id := hac
          have hy_s : y < G.size := lt_trans hy hlt
          have htb := G.trunc_bound hr
          simp only [hy_s, decide_true, ↓reduceDIte, true_and]
          exact ⟨by omega, htb.1, htb.2, G.expandLen_trunc hr⟩
      eval_start :=
        evalWithFuel_init G G.start.1 G.start.2 (4 * G.size) (by have := G.start.2; omega)
      reach_closed := hcl
      reach_iff_unproc := fun x _ => by
        constructor
        · intro hx_t
          rcases honly x.1 hx_t with hf | ⟨_, _, hreach⟩
          · simp at hf
          · have hlift : ∀ z : Fin G.size, Relation.ReflTransGen G.NonTruncChild G.start z →
                StateReach G.start.1 (initConvState G) z.1 := by
              intro z hz
              induction hz with
              | refl => exact .refl
              | tail _ hstep ih => exact .tail ih ((hedge _ _).mp hstep)
            exact hlift ⟨x.1, x.2⟩ hreach
        · intro hsr
          have hlift : ∀ u, StateReach G.start.1 (initConvState G) u →
              ∃ hu : u < G.size, Relation.ReflTransGen G.NonTruncChild G.start ⟨u, hu⟩ := by
            intro u hu
            induction hu with
            | refl => exact ⟨G.start.2, .refl⟩
            | tail _ hstep ih =>
              rcases ih with ⟨hu', hprev⟩
              have hv' : _ < G.size := hstep.2.1
              exact ⟨hv', .tail hprev ((hedge ⟨_, hu'⟩ ⟨_, hv'⟩).mpr hstep)⟩
          obtain ⟨_, hreach⟩ := hlift x.1 hsr
          exact isReachClosed_trans hcl (hself G.start.2) hreach
      reach_proc := fun id hid _ hge => by
        have hlt : id < G.size := hid; omega
      bucket_nodup := fun _ _ _ => List.nodup_nil
      bucket_mem := fun _ _ _ q => by
        simp only [initConvState, List.not_mem_nil, false_iff, not_and]
        intro h1 _ h2; omega
      size_pot := by
        rw [hact0]; change G.size + 0 + 8 * remNonTrunc G G.size + 4 * remTrunc G G.size ≤ _
        omega
      time_pot := by
        rw [hdist0]
        change (markReachableAux G G.start.1 (fun _ => false) 0).2 + 0 +
          5 * unreachCount G.size (markReachableAux G G.start.1 (fun _ => false) 0).1 +
          44 * G.size * (G.size + 1) ≤ _
        rw [hunr0] at hpot
        omega }

/-- Bucket-sorted list of surviving node IDs in increasing topological rank order. -/
def sortedAliveIds (G : CollageSystem α) (st : ConvState α G.size) : List ℕ :=
  let aliveIds := (List.range st.nextId).filter (fun id => st.alive id)
  (List.range (4 * G.size)).flatMap
    (fun r => aliveIds.filter (fun id => decide (st.rank id = r)))

/-! ### Semantic API lemmas for `CS2ICS` -/

theorem evalWithFuel_succ (rule : ℕ → CollageRule α) (fuel id : ℕ) :
    evalWithFuel rule (fuel + 1) id =
      match rule id with
      | .atomic a => [a]
      | .concat y z => evalWithFuel rule fuel y ++ evalWithFuel rule fuel z
      | .rep y r => repeatStr (evalWithFuel rule fuel y) r
      | .trunc y b e => slice (evalWithFuel rule fuel y) b e := by
  rfl

theorem nodeWF_atomic_iff {m : ℕ} {st : ConvState α m} {id : ℕ} {a : α}
    (hr : st.rule id = .atomic a) :
    NodeWF st id ↔ st.len id = 1 := by
  simp [NodeWF, hr]

theorem nodeWF_concat_iff {m : ℕ} {st : ConvState α m} {id y z : ℕ}
    (hr : st.rule id = .concat y z) :
    NodeWF st id ↔
      y < st.nextId ∧ z < st.nextId ∧ st.alive y = true ∧ st.alive z = true ∧
      st.rank y < st.rank id ∧ st.rank z < st.rank id ∧
      st.len id = st.len y + st.len z := by
  simp [NodeWF, hr]

theorem nodeWF_rep_iff {m : ℕ} {st : ConvState α m} {id y r : ℕ}
    (hr : st.rule id = .rep y r) :
    NodeWF st id ↔
      y < st.nextId ∧ st.alive y = true ∧ st.rank y < st.rank id ∧
      3 ≤ r ∧ st.len id = r * st.len y := by
  simp [NodeWF, hr]

theorem nodeWF_trunc_iff {m : ℕ} {st : ConvState α m} {id y b e : ℕ}
    (hr : st.rule id = .trunc y b e) :
    NodeWF st id ↔
      y < st.nextId ∧ st.alive y = true ∧ st.rank y < st.rank id ∧
      b < e ∧ e ≤ st.len y ∧ st.len id = e - b := by
  simp [NodeWF, hr]

theorem stateNonTruncEdge_iff {m : ℕ} {st : ConvState α m} {u v : ℕ} :
    StateNonTruncEdge st u v ↔
      u < st.nextId ∧ v < st.nextId ∧ st.alive u = true ∧ st.alive v = true ∧
        match st.rule u with
        | .concat y z => v = y ∨ v = z
        | .rep y _ => v = y
        | _ => False := by
  rfl

theorem stateReach_refl {m : ℕ} {startId : ℕ} {st : ConvState α m} :
    StateReach startId st startId := .refl

theorem stateReach_tail {m : ℕ} {startId : ℕ} {st : ConvState α m} {u v : ℕ}
    (hu : StateReach startId st u) (huv : StateNonTruncEdge st u v) :
    StateReach startId st v := .tail hu huv

theorem stateReach_trans {m : ℕ} {a b c : ℕ} {st : ConvState α m}
    (hab : StateReach a st b) (hbc : StateReach b st c) :
    StateReach a st c := Relation.ReflTransGen.trans hab hbc

theorem stateReach_of_edge {m : ℕ} {st : ConvState α m} {u v : ℕ}
    (h : StateNonTruncEdge st u v) : StateReach u st v := .single h

theorem stateReach_ind {m : ℕ} {startId : ℕ} {st : ConvState α m} {P : ℕ → Prop}
    (hrefl : P startId)
    (htail : ∀ {a b}, StateReach startId st a → StateNonTruncEdge st a b → P a → P b) :
    ∀ {u}, StateReach startId st u → P u := by
  intro u hu
  induction hu with
  | refl => exact hrefl
  | tail ha hab ih => exact htail ha hab ih

theorem isReachClosed_apply {G : CollageSystem α} {reach : ℕ → Bool}
    (hcl : IsReachClosed G reach) {u v : Fin G.size}
    (hu : reach u.1 = true) (huv : G.NonTruncChild u v) : reach v.1 = true :=
  hcl u hu v huv

theorem activeCount_zero {m : ℕ} (buckets : Fin m → List ℕ) :
    activeCount 0 buckets = 0 := by simp [activeCount]

theorem distPot_zero {m : ℕ} (buckets : Fin m → List ℕ) :
    distPot 0 buckets = 0 := by simp [distPot]

theorem remNonTrunc_zero (G : CollageSystem α) : remNonTrunc G 0 = 0 := by
  simp [remNonTrunc]

theorem remTrunc_zero (G : CollageSystem α) : remTrunc G 0 = 0 := by
  simp [remTrunc]

theorem no_non_bucket_ref_to_unreach {G : CollageSystem α} {x : Fin G.size}
    {st : ConvState α G.size} (hinv : ConvInv G (x.1 + 1) st)
    (hunreach : st.reach x.1 = false) {id : ℕ}
    (hid : id < st.nextId) (hal : st.alive id = true) (hnot : id ∉ st.buckets x) :
    match st.rule id with
    | .atomic _ => True
    | .concat y z => y ≠ x.1 ∧ z ≠ x.1
    | .rep y _ => y ≠ x.1
    | .trunc y _ _ => y ≠ x.1 := by
  have hwf := hinv.wf id hid hal
  unfold NodeWF at hwf
  have hnotreach : ¬ StateReach G.start.1 st x.1 := by
    intro hr
    have := (hinv.reach_iff_unproc x (Nat.lt_succ_self _)).mpr hr
    rw [hunreach] at this; exact Bool.false_ne_true this
  have hne_or_proc : id < x.1 + 1 → ∀ c, st.rank c < st.rank id → c ≠ x.1 := by
    intro hlt c hc heq
    subst heq
    have h1 := hinv.orig_rank ⟨id, lt_of_lt_of_le hlt hinv.t_le⟩
    have h2 := hinv.orig_rank x
    dsimp only at h1; omega
  cases hr : st.rule id with
  | atomic _ => trivial
  | concat y z =>
    rw [hr] at hwf
    constructor <;> intro heq
    · by_cases hlt : id < x.1 + 1
      · exact hne_or_proc hlt y hwf.2.2.2.2.1 heq
      · have hr_id := hinv.reach_proc id hid hal (by omega)
        have hedge : StateNonTruncEdge st id x.1 := by
          refine ⟨hid, lt_of_lt_of_le x.2 hinv.nextId_ge, hal,
            (hinv.orig_unproc x (Nat.lt_succ_self _)).1, ?_⟩
          rw [hr]; exact Or.inl heq.symm
        exact hnotreach (.tail hr_id hedge)
    · by_cases hlt : id < x.1 + 1
      · exact hne_or_proc hlt z hwf.2.2.2.2.2.1 heq
      · have hr_id := hinv.reach_proc id hid hal (by omega)
        have hedge : StateNonTruncEdge st id x.1 := by
          refine ⟨hid, lt_of_lt_of_le x.2 hinv.nextId_ge, hal,
            (hinv.orig_unproc x (Nat.lt_succ_self _)).1, ?_⟩
          rw [hr]; exact Or.inr heq.symm
        exact hnotreach (.tail hr_id hedge)
  | rep y r =>
    rw [hr] at hwf
    intro heq
    by_cases hlt : id < x.1 + 1
    · exact hne_or_proc hlt y hwf.2.2.1 heq
    · have hr_id := hinv.reach_proc id hid hal (by omega)
      have hedge : StateNonTruncEdge st id x.1 := by
        refine ⟨hid, lt_of_lt_of_le x.2 hinv.nextId_ge, hal,
          (hinv.orig_unproc x (Nat.lt_succ_self _)).1, ?_⟩
        rw [hr]; exact heq.symm
      exact hnotreach (.tail hr_id hedge)
  | trunc y b e =>
    rw [hr] at hwf
    intro heq
    by_cases hlt : id < x.1 + 1
    · exact hne_or_proc hlt y hwf.2.2.1 heq
    · subst heq
      have hmem := (hinv.bucket_mem x (Nat.lt_succ_self _) hunreach id).mpr
        ⟨hid, hal, by omega, b, e, hr⟩
      exact hnot hmem

theorem evalWithFuel_preserve_on_rewrite {m : ℕ} {st₁ st₂ : ConvState α m} {F : ℕ}
    (hwf₁ : ∀ id < st₁.nextId, st₁.alive id = true → NodeWF st₁ id)
    (hwf₂ : ∀ id < st₂.nextId, st₂.alive id = true → NodeWF st₂ id)
    (hrank₁ : ∀ id < st₁.nextId, st₁.alive id = true → st₁.rank id < F)
    (hrank₂ : ∀ id < st₂.nextId, st₂.alive id = true → st₂.rank id < F)
    (hnext : st₁.nextId ≤ st₂.nextId)
    (hstep : ∀ id < st₁.nextId, st₁.alive id = true → st₂.alive id = true →
      evalWithFuel st₂.rule F id = evalWithFuel st₁.rule F id ∨
        (st₂.rule id = st₁.rule id ∧
          match st₁.rule id with
          | .atomic _ => True
          | .concat y z => st₂.alive y = true ∧ st₂.alive z = true
          | .rep y _ => st₂.alive y = true
          | .trunc y _ _ => st₂.alive y = true)) :
    ∀ id < st₁.nextId, st₁.alive id = true → st₂.alive id = true →
      evalWithFuel st₂.rule F id = evalWithFuel st₁.rule F id := by
  intro id
  have hmain : ∀ r id, st₁.rank id = r → id < st₁.nextId → st₁.alive id = true →
      st₂.alive id = true → evalWithFuel st₂.rule F id = evalWithFuel st₁.rule F id := by
    intro r
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro id hrk hid hal₁ hal₂
      rcases hstep id hid hal₁ hal₂ with hdirect | ⟨hreq, hch⟩
      · exact hdirect
      · have hn₁ := hwf₁ id hid hal₁
        have hn₂ := hwf₂ id (lt_of_lt_of_le hid hnext) hal₂
        have hrF₁ := hrank₁ id hid hal₁
        have hrF₂ := hrank₂ id (lt_of_lt_of_le hid hnext) hal₂
        obtain ⟨F', rfl⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
        unfold NodeWF at hn₁ hn₂
        simp only [evalWithFuel, hreq]
        cases hr : st₁.rule id with
        | atomic a => rfl
        | concat y z =>
          rw [hr] at hn₁ hch; rw [hreq, hr] at hn₂; dsimp only
          have hy := ih (st₁.rank y) (by omega) y rfl hn₁.1 hn₁.2.2.1 hch.1
          have hz := ih (st₁.rank z) (by omega) z rfl hn₁.2.1 hn₁.2.2.2.1 hch.2
          rw [evalWithFuel_indep hwf₂ F' (F' + 1) y hn₂.1 hn₂.2.2.1 (by omega) (by omega),
              evalWithFuel_indep hwf₂ F' (F' + 1) z hn₂.2.1 hn₂.2.2.2.1 (by omega) (by omega),
              evalWithFuel_indep hwf₁ F' (F' + 1) y hn₁.1 hn₁.2.2.1 (by omega) (by omega),
              evalWithFuel_indep hwf₁ F' (F' + 1) z hn₁.2.1 hn₁.2.2.2.1 (by omega) (by omega),
              hy, hz]
        | rep y k =>
          rw [hr] at hn₁ hch; rw [hreq, hr] at hn₂; dsimp only
          have hy := ih (st₁.rank y) (by omega) y rfl hn₁.1 hn₁.2.1 hch
          rw [evalWithFuel_indep hwf₂ F' (F' + 1) y hn₂.1 hn₂.2.1 (by omega) (by omega),
              evalWithFuel_indep hwf₁ F' (F' + 1) y hn₁.1 hn₁.2.1 (by omega) (by omega), hy]
        | trunc y b e =>
          rw [hr] at hn₁ hch; rw [hreq, hr] at hn₂; dsimp only
          have hy := ih (st₁.rank y) (by omega) y rfl hn₁.1 hn₁.2.1 hch
          rw [evalWithFuel_indep hwf₂ F' (F' + 1) y hn₂.1 hn₂.2.1 (by omega) (by omega),
              evalWithFuel_indep hwf₁ F' (F' + 1) y hn₁.1 hn₁.2.1 (by omega) (by omega), hy]
  exact hmain (st₁.rank id) id rfl

theorem sortedAliveIds_spec (G : CollageSystem α) (st : ConvState α G.size)
    (hrank : ∀ id < st.nextId, st.alive id = true → st.rank id < 4 * G.size) :
    let L := sortedAliveIds G st
    (∀ id, id ∈ L ↔ id < st.nextId ∧ st.alive id = true) ∧
    L.Nodup ∧
    L.length ≤ st.nextId ∧
    (∀ i j (hi : i < L.length) (hj : j < L.length), i < j → st.rank L[i] ≤ st.rank L[j]) := by
  dsimp only
  unfold sortedAliveIds
  set aliveIds := (List.range st.nextId).filter (fun id => st.alive id)
  have halive_mem : ∀ id, id ∈ aliveIds ↔ id < st.nextId ∧ st.alive id = true := by
    intro id; simp [aliveIds]
  have halive_nd : aliveIds.Nodup := List.Nodup.filter _ List.nodup_range
  set L := (List.range (4 * G.size)).flatMap
    (fun r => aliveIds.filter (fun id => decide (st.rank id = r)))
  have hmem : ∀ id, id ∈ L ↔ id < st.nextId ∧ st.alive id = true := by
    intro id
    simp only [L, List.mem_flatMap, List.mem_range, List.mem_filter, decide_eq_true_eq, halive_mem]
    constructor
    · rintro ⟨_, _, ⟨h1, h2⟩, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨st.rank id, hrank id h1 h2, ⟨h1, h2⟩, rfl⟩
  have hnd : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun r _ => List.Nodup.filter _ halive_nd, ?_⟩
    exact List.Pairwise.imp_of_mem (fun {r₁ r₂} _ _ hne => by
      intro x hx1 hx2
      simp only [List.mem_filter, decide_eq_true_eq] at hx1 hx2
      exact hne (hx1.2.symm.trans hx2.2)) List.nodup_range
  have hlen : L.length ≤ st.nextId := by
    rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_range st.nextId]
    refine Finset.card_le_card (fun id hid => ?_)
    rw [List.mem_toFinset, hmem] at hid
    exact Finset.mem_range.mpr hid.1
  have hpw : L.Pairwise (fun a b => st.rank a ≤ st.rank b) := by
    rw [List.pairwise_flatMap]
    refine ⟨fun r _ => ?_, ?_⟩
    · refine List.Pairwise.imp_of_mem (fun {a b} ha hb _ => ?_) (List.Nodup.filter _ halive_nd)
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      omega
    · refine List.Pairwise.imp_of_mem (fun {r₁ r₂} _ _ hlt => ?_) List.pairwise_lt_range
      intro a ha b hb
      simp only [List.mem_filter, decide_eq_true_eq] at ha hb
      omega
  refine ⟨hmem, hnd, hlen, fun i j hi hj hij => ?_⟩
  exact List.pairwise_iff_getElem.mp hpw i j hi hj hij

end ConversionState

end Papers.arxiv_2509_11602
