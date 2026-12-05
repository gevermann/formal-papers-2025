module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.ReachabilityDoubleCountDefs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Inner Loop Correctness (`pathGuess` and `uLoop`) for `layeredDCQM`

Defines the valid-instance context `DCValidCtx` and proves the inner loop lemmas (`pathGuess` and
`uLoop`) for the stack-free layered double-counting machine `layeredDCQM`.
-/

public section

namespace Papers.arxiv_2512_09374

open _root_.Turing _root_.Turing.MultiTapeTM Cslib Cslib.Complexity

section LayeredDCProof

/-- Bundled valid-instance context for `layeredDCQM` loop proofs. -/
structure DCValidCtx (E SInit SEdge SWeight : Type) where
  /-- Binary encoding of backend environments. -/
  encE : E ↪ List Bool
  /-- Binary encoding of init subroutine states. -/
  encI : SInit ↪ List Bool
  /-- Binary encoding of edge-query subroutine states. -/
  encEd : SEdge ↪ List Bool
  /-- Binary encoding of weight-query subroutine states. -/
  encW : SWeight ↪ List Bool
  /-- Backend implementing init, edge, and weight queries. -/
  B : LayeredDCBackend E SInit SEdge SWeight
  /-- Encoded input bitstring. -/
  input : List Bool
  /-- Maximum encoded state bit-length bound. -/
  Smax : ℕ
  /-- Maximum input head position bound. -/
  PosMax : ℕ
  /-- Maximum encoded state length of the edge-query subroutine. -/
  subEdMax : ℕ
  /-- Maximum encoded state length of the weight-query subroutine. -/
  subWMax : ℕ
  /-- Step-fuel bound for each edge-query subroutine call. -/
  tEd : ℕ
  /-- Step-fuel bound for each weight-query subroutine call. -/
  tW : ℕ
  /-- Width of the target rectangular layered digraph. -/
  width : ℕ
  /-- Depth of the target rectangular layered digraph. -/
  depth : ℕ
  /-- Block span `2 ^ blockExp` checked by the double-counting sweep. -/
  span : ℕ
  /-- Query mode (`0` = weight check, `1` = distance eval, `2` = reach eval). -/
  evalMode : ℕ
  /-- Start layer for evaluation queries. -/
  startL : ℕ
  /-- Start vertex index for evaluation queries. -/
  startV : ℕ
  /-- Target layer for evaluation queries. -/
  targetL : ℕ
  /-- Target vertex index for evaluation queries. -/
  targetV : ℕ
  /-- Target weight threshold for distance-evaluation queries. -/
  targetW : ℕ
  /-- Decoded backend environment. -/
  env : E
  /-- Underlying rectangular layered digraph. -/
  G : RectLayeredDigraph
  /-- Vertex weight function `l ↦ u ↦ w l u`. -/
  w : ℕ → ℕ → ℕ
  /-- Upper bound on every single vertex weight. -/
  Wmax : ℕ
  /-- Log-base-2 block-span exponent. -/
  blockExp : ℕ
  hw1 : 1 ≤ width
  hsp1 : 1 ≤ span
  hGw : G.width = width
  hGd : G.depth = depth
  hGsp : span = 2 ^ blockExp
  hWle : ∀ l ≤ depth, ∀ u < width, w l u ≤ Wmax
  hEdRun : ∀ l < depth, ∀ u < width, ∀ v < width,
    ∃ se1, DetSubRun encEd B.edgeDone B.actEdge B.nextEdge input subEdMax PosMax tEd
      (B.startEdge (env, l, u, v)) se1 ∧ B.edgeAns se1 = G.edge l u v
  hWRun : ∀ l ≤ depth, ∀ u < width,
    ∃ sw1, DetSubRun encW B.weightDone B.actWeight B.nextWeight input subWMax PosMax tW
      (B.startWeight (env, l, u)) sw1 ∧ B.weightAns sw1 = w l u
  hSbd : ∀ (ctrl : DCCtrl) (inn : DCInner) (flg : DCFlags) (se : SEdge) (sw : SWeight),
    (∀ x ∈ [ctrl.1, ctrl.2.1, ctrl.2.2.1, ctrl.2.2.2.1, ctrl.2.2.2.2.1, ctrl.2.2.2.2.2.1,
        ctrl.2.2.2.2.2.2.1, ctrl.2.2.2.2.2.2.2,
        inn.1, inn.2.1, inn.2.2.1, inn.2.2.2.1, inn.2.2.2.2.1, inn.2.2.2.2.2.1,
        inn.2.2.2.2.2.2.1, inn.2.2.2.2.2.2.2, flg.2.1, flg.2.2.2.2.1, flg.2.2.2.2.2],
      x ≤ (width + 1) * (depth + 1) * (Wmax + 1) + 20) →
    (encEd se).length ≤ subEdMax → (encW sw).length ≤ subWMax →
    (encDCState encE encI encEd encW
      (((width, depth, span, evalMode, startL, startV, targetL, targetV, targetW), env),
        ctrl, inn, flg, B.initState, se, sw)).length ≤ Smax
  hDefEd : (encEd B.defaultEdge).length ≤ subEdMax
  hDefW : (encW B.defaultWeight).length ≤ subWMax

namespace DCValidCtx

variable {E SInit SEdge SWeight : Type} (C : DCValidCtx E SInit SEdge SWeight)

/-- Layered double-counting query machine for backend `C.B`. -/
abbrev M := layeredDCQM C.B
/-- Binary encoding of full double-counting machine states. -/
abbrev encS := encDCState C.encE C.encI C.encEd C.encW
/-- Packed `DCParams` tuple matching `C`. -/
abbrev params : DCParams E :=
  ((C.width, C.depth, C.span, C.evalMode, C.startL, C.startV, C.targetL, C.targetV, C.targetW),
    C.env)
/-- Curried vertex weight function on `Fin (depth + 1) × Fin width`. -/
abbrev wV : Fin (C.G.depth + 1) × Fin C.G.width → ℕ := fun x => C.w x.1.val x.2.val
/-- Fuel bound for a single path-verification inner run. -/
abbrev fPath : ℕ := (C.depth + 1) * (C.width + C.tEd + C.tW + 6) + C.tEd + 6
/-- Fuel bound for iterating over all vertices `u` at one layer. -/
abbrev fU : ℕ := (C.width + 1) * (C.fPath + 3) + 4
/-- Fuel bound for iterating over all target vertices `v` at one layer. -/
abbrev fV : ℕ := (C.width + 1) * (C.fU + C.tW + 6) + 4
/-- Fuel bound for iterating over all relative layer offsets `k`. -/
abbrev fK : ℕ := (C.depth + 1) * (C.fV + 4) + 4
/-- Maximum step offset remaining inside the block containing layer `l0`. -/
abbrev kMaxOf (l0 : ℕ) : ℕ := min ((l0 / C.span + 1) * C.span) C.depth - l0

theorem params_eq :
    C.params =
      ((C.width, C.depth, C.span, C.evalMode, C.startL, C.startV, C.targetL, C.targetV, C.targetW),
        C.env) := rfl

theorem kMaxOf_eq (l0 : ℕ) : C.kMaxOf l0 = min ((l0 / C.span + 1) * C.span) C.depth - l0 := rfl

theorem tailPathWeight_le_mul_Wmax {a b : Fin (C.G.depth + 1) × Fin C.G.width}
    (p : C.G.toLayeredDigraph.Path a b) :
    tailPathWeight C.wV p ≤ p.length * C.Wmax := by
  let _ := C.G.toLayeredDigraph.toQuiver
  induction p with
  | nil => rw [tailPathWeight_nil]; exact Nat.zero_le _
  | @cons u v q e ih =>
    rw [tailPathWeight_cons]
    have hvW : C.wV v ≤ C.Wmax :=
      C.hWle v.1.val (by have := v.1.isLt; have := C.hGd; omega) v.2.val (C.hGw ▸ v.2.isLt)
    have hlen : LayeredDigraph.Path.length (q.cons e) = LayeredDigraph.Path.length q + 1 := rfl
    rw [hlen, Nat.add_mul, one_mul]
    omega

theorem wmax_path {l0 s k v d : ℕ} (hk : l0 + k ≤ C.depth) (_hs : s < C.width)
    (hv : v < C.width) (h : layerMinDist C.G C.w l0 s k v = some d) : d ≤ k * C.Wmax := by
  induction k generalizing v d with
  | zero =>
    simp only [layerMinDist_zero] at h
    by_cases hvs : v = s
    · simp only [hvs, ↓reduceIte, Option.some.injEq] at h; omega
    · simp only [hvs, ↓reduceIte] at h; cases h
  | succ k ih =>
    rw [layerMinDist_succ, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    obtain ⟨⟨u, hu, _, hlu⟩, _⟩ := (bestPredDist_eq_some_iff C.G C.w l0 s k v b).mp hb
    have h1 := ih (by omega) (C.hGw ▸ hu) hlu
    have h2 := C.hWle (l0 + k + 1) (by omega) v hv
    have hmul : (k + 1) * C.Wmax = k * C.Wmax + C.Wmax := by ring
    omega

theorem sumPref_le {l0 s k m : ℕ} (hk : l0 + k ≤ C.depth) (hs : s < C.width)
    (hm : m ≤ C.width) : layerSumPrefix C.G C.w l0 s k m ≤ m * (k * C.Wmax) := by
  induction m with
  | zero => simp [layerSumPrefix_zero]
  | succ m ih =>
    rw [layerSumPrefix_succ]
    have h1 := ih (by omega)
    have h2 : (layerMinDist C.G C.w l0 s k m).getD 0 ≤ k * C.Wmax := by
      cases hlm : layerMinDist C.G C.w l0 s k m with
      | none => simp
      | some d => exact C.wmax_path hk hs (by omega) hlm
    have hmul : (m + 1) * (k * C.Wmax) = m * (k * C.Wmax) + k * C.Wmax := by ring
    omega

theorem reachPref_le (l0 s k m : ℕ) : layerReachPrefix C.G C.w l0 s k m ≤ m := by
  rw [layerReachPrefix_eq]
  exact (List.length_filter_le _ _).trans (by simp)

theorem sz (ph l0 s k cK sK nc ns v u sc ss st cv ca pw bw ed rt : ℕ)
    (bf bu eh : Bool) (se : SEdge) (sw : SWeight)
    (hph : ph ≤ 20) (hl0 : l0 ≤ C.depth) (hs : s ≤ C.width) (hk : k ≤ C.depth)
    (hcK : cK ≤ C.width) (hsK : sK ≤ C.width * (C.depth * C.Wmax))
    (hnc : nc ≤ C.width) (hns : ns ≤ C.width * (C.depth * C.Wmax))
    (hv : v ≤ C.width) (hu : u ≤ C.width) (hsc : sc ≤ C.width)
    (hss : ss ≤ C.width * (C.depth * C.Wmax)) (hst : st ≤ C.depth)
    (hcv : cv ≤ C.width) (hca : ca ≤ C.width) (hpw : pw ≤ C.depth * C.Wmax)
    (hbw : bw ≤ C.depth * C.Wmax) (hed : ed ≤ C.depth * C.Wmax) (hrt : rt ≤ 5)
    (hse : (C.encEd se).length ≤ C.subEdMax) (hsw : (C.encW sw).length ≤ C.subWMax) :
    (C.encS (C.params, (ph, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, st, cv, ca, pw),
      (bf, bw, bu, eh, ed, rt), C.B.initState, se, sw)).length ≤ C.Smax := by
  have hmul1 : C.width * (C.depth * C.Wmax) ≤ (C.width + 1) * (C.depth + 1) * (C.Wmax + 1) := by
    have h1 : C.width * (C.depth * C.Wmax) = C.width * C.depth * C.Wmax := by ring
    rw [h1]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) (Nat.le_succ _)
  have hmul2 : C.depth * C.Wmax ≤ (C.width + 1) * (C.depth + 1) * (C.Wmax + 1) :=
    (Nat.le_mul_of_pos_left _ C.hw1).trans hmul1
  have hmw : C.width ≤ (C.width + 1) * (C.depth + 1) * (C.Wmax + 1) := by
    have h1 : C.width + 1 ≤ (C.width + 1) * ((C.depth + 1) * (C.Wmax + 1)) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have h2 : (C.width + 1) * ((C.depth + 1) * (C.Wmax + 1)) =
        (C.width + 1) * (C.depth + 1) * (C.Wmax + 1) := by ring
    omega
  have hmd : C.depth ≤ (C.width + 1) * (C.depth + 1) * (C.Wmax + 1) := by
    have h1 : C.depth + 1 ≤ (C.depth + 1) * ((C.width + 1) * (C.Wmax + 1)) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have h2 : (C.depth + 1) * ((C.width + 1) * (C.Wmax + 1)) =
        (C.width + 1) * (C.depth + 1) * (C.Wmax + 1) := by ring
    omega
  refine C.hSbd _ _ _ se sw ?_ hse hsw
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem rejRun (f l0 s k cK sK nc ns v u sc ss st cv ca pw bw ed rt : ℕ)
    (bf bu eh : Bool) (hl0 : l0 ≤ C.depth) (hs : s ≤ C.width) (hk : k ≤ C.depth)
    (hcK : cK ≤ C.width) (hsK : sK ≤ C.width * (C.depth * C.Wmax))
    (hnc : nc ≤ C.width) (hns : ns ≤ C.width * (C.depth * C.Wmax))
    (hv : v ≤ C.width) (hu : u ≤ C.width) (hsc : sc ≤ C.width)
    (hss : ss ≤ C.width * (C.depth * C.Wmax)) (hst : st ≤ C.depth)
    (hcv : cv ≤ C.width) (hca : ca ≤ C.width) (hpw : pw ≤ C.depth * C.Wmax)
    (hbw : bw ≤ C.depth * C.Wmax) (hed : ed ≤ C.depth * C.Wmax) (hrt : rt ≤ 5) :
    C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (f + 1)
      (C.params, (19, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, st, cv, ca, pw),
        (bf, bw, bu, eh, ed, rt), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] ∧
    C.M.acceptCount C.input (f + 1)
      (C.params, (19, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, st, cv, ca, pw),
        (bf, bw, bu, eh, ed, rt), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] = 0 := by
  have hact : C.M.action (C.params, (19, l0, s, k, cK, sK, nc, ns),
      (v, u, sc, ss, st, cv, ca, pw), (bf, bw, bu, eh, ed, rt),
      C.B.initState, C.B.defaultEdge, C.B.defaultWeight) = .emitReject := by
    simp [layeredDCQM_action]
  exact ⟨.emitReject (C.sz 19 l0 s k cK sK nc ns v u sc ss st cv ca pw bw ed rt bf bu eh
      C.B.defaultEdge C.B.defaultWeight (by omega) hl0 hs hk hcK hsK hnc hns hv hu hsc hss hst
      hcv hca hpw hbw hed hrt C.hDefEd C.hDefW) hact,
    by simp [StackNondetQM.acceptCount_succ, hact]⟩

/-- Lemma A: Phase 5 (`pathGuess`) sums `acceptCount` over all layered paths from
`(l0 + step, curV)` to `(l0 + k, u)`. -/
theorem pathGuess (rem : ℕ) :
    ∀ (l0 s k cK sK nc ns v u sc ss step curV pw bw ed rt : ℕ) (bf bu eh : Bool) (fAfter : ℕ)
      (_ : l0 < C.depth) (_ : s < C.width) (hk : l0 + k + 1 ≤ C.depth) (_ : step + rem = k)
      (_ : cK ≤ C.width) (_ : sK ≤ C.width * (C.depth * C.Wmax))
      (_ : nc ≤ C.width) (_ : ns ≤ C.width * (C.depth * C.Wmax))
      (_ : v < C.width) (hu : u < C.width) (_ : sc < C.width)
      (_ : ss + k * C.Wmax ≤ C.width * (C.depth * C.Wmax))
      (hcv : curV < C.width) (_ : pw ≤ step * C.Wmax)
      (_ : bw ≤ C.depth * C.Wmax) (_ : ed ≤ C.depth * C.Wmax) (_ : rt ≤ 5),
      let cont (totW : ℕ) :=
        let nb := if C.G.edge (l0 + k) u v then updateBest (bf, bw, bu) totW else (bf, bw, bu)
        (C.params, (4, l0, s, k, cK, sK, nc, ns), (v, u + 1, sc + 1, ss + totW, 0, 0, 0, 0),
          (nb.1, nb.2.1, nb.2.2, eh, ed, 1), C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
      (∀ p : C.G.toLayeredDigraph.Path
          (⟨l0 + step, by have := C.hGd; omega⟩, ⟨curV, C.hGw ▸ hcv⟩)
          (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, C.hGw ▸ hu⟩),
        C.M.BoundedExec C.encS C.input C.Smax C.PosMax false fAfter
          (cont (pw + tailPathWeight C.wV p)) []) →
      C.M.BoundedExec C.encS C.input C.Smax C.PosMax false
        (rem * (C.width + C.tEd + C.tW + 6) + C.tEd + 4 + fAfter)
        (C.params, (5, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, step, curV, 0, pw),
          (bf, bw, bu, eh, ed, rt), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] ∧
      C.M.acceptCount C.input (rem * (C.width + C.tEd + C.tW + 6) + C.tEd + 4 + fAfter)
        (C.params, (5, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, step, curV, 0, pw),
          (bf, bw, bu, eh, ed, rt), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] =
        let _ := Classical.decEq (C.G.toLayeredDigraph.Path
          (⟨l0 + step, by have := C.hGd; omega⟩, ⟨curV, C.hGw ▸ hcv⟩)
          (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, C.hGw ▸ hu⟩))
        ∑ p ∈ (Set.toFinite (Set.univ : Set (C.G.toLayeredDigraph.Path
            (⟨l0 + step, by have := C.hGd; omega⟩, ⟨curV, C.hGw ▸ hcv⟩)
            (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, C.hGw ▸ hu⟩)))).toFinset,
          C.M.acceptCount C.input fAfter (cont (pw + tailPathWeight C.wV p)) [] := by
  classical
  let _ := C.G.toLayeredDigraph.toQuiver
  induction rem with
  | zero =>
    intro l0 s k cK sK nc ns v u sc ss step curV pw bw ed rt bf bu eh fAfter
      hl0 hs hk hstep hcK hsK hnc hns hv hu hsc hss hcv hpw hbw hed hrt cont hCont
    obtain rfl : k = step := by omega
    let st5 : DCState E SInit SEdge SWeight :=
      (C.params, (5, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, k, curV, 0, pw),
        (bf, bw, bu, eh, ed, rt), C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact5 : C.M.action st5 = .nop := by simp [st5, layeredDCQM_action]
    have hpw_le : pw ≤ C.depth * C.Wmax := hpw.trans (Nat.mul_le_mul_right C.Wmax (by omega))
    have hss_le : ss ≤ C.width * (C.depth * C.Wmax) := by omega
    have hSz5 := C.sz 5 l0 s k cK sK nc ns v u sc ss k curV 0 pw bw ed rt bf bu eh
      C.B.defaultEdge C.B.defaultWeight (by omega) hl0.le hs.le (by omega) hcK hsK hnc hns hv.le
      hu.le hsc.le hss_le (by omega) hcv.le (Nat.zero_le _) hpw_le hbw hed hrt C.hDefEd C.hDefW
    by_cases hcu : curV = u
    · subst hcu
      have hnxt5 : C.M.next (st5, none) =
          (C.params, (16, l0, s, k, cK, sK, nc, ns), (v, curV, sc + 1, ss + pw, k, curV, 0, pw),
            (bf, bw, bu, eh, ed, 1), C.B.initState, C.B.startEdge (C.env, l0 + k, curV, v),
            C.B.defaultWeight) := by simp [st5, layeredDCQM_next]
      obtain ⟨se1, hse1, hans1⟩ := C.hEdRun (l0 + k) (by omega) curV hcv v hv
      have hDoneE := hse1.done_eq_true
      have hnxt16 : C.M.next ((C.params, (16, l0, s, k, cK, sK, nc, ns),
          (v, curV, sc + 1, ss + pw, k, curV, 0, pw), (bf, bw, bu, eh, ed, 1),
          C.B.initState, se1, C.B.defaultWeight), none) = cont pw := by
        simp only [layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hDoneE, ↓reduceIte,
          hans1, cont]
      have hss1 : ss + pw ≤ C.width * (C.depth * C.Wmax) := by omega
      have hC0 : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false fAfter (cont pw) [] := by
        simpa only [tailPathWeight_nil, add_zero] using hCont Quiver.Path.nil
      obtain ⟨hBE, hAE⟩ := edgeSub_run C.B (params := C.params) hse1
        (fun se hse => C.sz 16 l0 s k cK sK nc ns v curV (sc + 1) (ss + pw) k curV 0 pw bw ed 1
          bf bu eh se C.B.defaultWeight (by omega) hl0.le hs.le (by omega) hcK hsK hnc hns hv.le
          hu.le (by omega) hss1 (by omega) hcv.le (Nat.zero_le _) hpw_le hbw hed (by omega) hse
          C.hDefW)
        (by rw [hnxt16]; exact hC0)
      have hB5 : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false
          (C.tEd + 1 + fAfter + 1) st5 [] :=
        .nop hSz5 hact5 (by rw [hnxt5]; exact hBE)
      have hle_f : C.tEd + 1 + fAfter + 1 ≤
          0 * (C.width + C.tEd + C.tW + 6) + C.tEd + 4 + fAfter := by omega
      refine ⟨hB5.mono_fuel hle_f, ?_⟩
      rw [hB5.acceptCount_eq_of_le hle_f]
      rw [StackNondetQM.acceptCount_succ, hact5]; dsimp only
      rw [hnxt5, hAE, hnxt16]
      have hlk : l0 + k < C.G.depth + 1 := by have := C.hGd; omega
      have huniv : (Set.toFinite (Set.univ : Set (C.G.toLayeredDigraph.Path
          (⟨l0 + k, hlk⟩, ⟨curV, C.hGw ▸ hcv⟩)
          (⟨l0 + k, hlk⟩, ⟨curV, C.hGw ▸ hu⟩)))).toFinset = {Quiver.Path.nil} := by
        ext p
        simp only [Set.Finite.mem_toFinset, Set.mem_univ, Finset.mem_singleton, true_iff]
        exact LayeredDigraph.Path.eq_of_layer_le_succ
          (by simp [RectLayeredDigraph.toLayeredDigraph_layer]) p Quiver.Path.nil
      rw [huniv, Finset.sum_singleton, tailPathWeight_nil, add_zero]
    · have hnxt5 : C.M.next (st5, none) =
          (C.params, (19, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, k, curV, 0, pw),
            (bf, bw, bu, eh, ed, rt), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
        simp only [st5, layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, lt_self_iff_false,
          hcu, ↓reduceIte]
      obtain ⟨hBR, hAR⟩ := C.rejRun (C.tEd + 2 + fAfter) l0 s k cK sK nc ns v u sc ss k curV 0 pw
        bw ed rt bf bu eh hl0.le hs.le (by omega) hcK hsK hnc hns hv.le hu.le hsc.le hss_le
        (by omega) hcv.le (Nat.zero_le _) hpw_le hbw hed hrt
      rw [show 0 * (C.width + C.tEd + C.tW + 6) + C.tEd + 4 + fAfter =
        (C.tEd + 2 + fAfter + 1) + 1 by omega]
      refine ⟨.nop hSz5 hact5 (by rw [hnxt5]; exact hBR), ?_⟩
      change C.M.acceptCount C.input _ st5 [] = _
      rw [StackNondetQM.acceptCount_succ, hact5]; dsimp only
      rw [hnxt5, hAR]
      have hemp : (Set.toFinite (Set.univ : Set (C.G.toLayeredDigraph.Path
          (⟨l0 + k, by have := C.hGd; omega⟩, ⟨curV, C.hGw ▸ hcv⟩)
          (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, C.hGw ▸ hu⟩)))).toFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p _
        have hlen := p.layer_end
        change l0 + k = l0 + k + p.length at hlen
        have hp0 : p.length = 0 := by omega
        have heq := Quiver.Path.eq_of_length_zero p hp0
        exact hcu (congrArg (fun x : Fin (C.G.depth + 1) × Fin C.G.width => x.2.val) heq)
      rw [hemp, Finset.sum_empty]
  | succ rem ih =>
    intro l0 s k cK sK nc ns v u sc ss step curV pw bw ed rt bf bu eh fAfter
      hl0 hs hk hstep hcK hsK hnc hns hv hu hsc hss hcv hpw hbw hed hrt cont hCont
    have hlt_sk : step < k := by omega
    have hpw_le : pw ≤ C.depth * C.Wmax := hpw.trans (Nat.mul_le_mul_right C.Wmax (by omega))
    have hss_le : ss ≤ C.width * (C.depth * C.Wmax) := by omega
    have hconsW : ∀ {a b c : Fin (C.G.depth + 1) × Fin C.G.width}
        (he : C.G.toLayeredDigraph.Adj a b) (q : C.G.toLayeredDigraph.Path b c),
        tailPathWeight C.wV ((LayeredDigraph.Path.ofAdj he).comp q) =
          C.wV b + tailPathWeight C.wV q := by
      intro a b c he q
      induction q with
      | nil =>
        simp only [LayeredDigraph.Path.comp, Quiver.Path.comp_nil, LayeredDigraph.Path.ofAdj,
          tailPathWeight_nil, add_zero]
        change tailPathWeight C.wV (Quiver.Path.nil.cons (PLift.up he)) = C.wV b
        rw [tailPathWeight_cons, tailPathWeight_nil, zero_add]
      | cons q' e' ihq =>
        simp only [LayeredDigraph.Path.comp, Quiver.Path.comp_cons, tailPathWeight_cons]
        change tailPathWeight C.wV ((LayeredDigraph.Path.ofAdj he).comp q') + _ = _
        rw [ihq, add_assoc]
    let fStep := rem * (C.width + C.tEd + C.tW + 6) + C.tEd + 4 + fAfter
    have hCandLoop : ∀ m ≤ C.width,
        C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (m + (C.tEd + C.tW + 5) + fStep)
          (C.params, (6, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, step, curV, C.width - m, pw),
            (bf, bw, bu, eh, ed, rt), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] ∧
        C.M.acceptCount C.input (m + (C.tEd + C.tW + 5) + fStep)
          (C.params, (6, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, step, curV, C.width - m, pw),
            (bf, bw, bu, eh, ed, rt), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] =
          ∑ cand ∈ (Finset.Ico (C.width - m) C.width).filter (fun c => C.G.edge (l0 + step) curV c),
            if hcW : cand < C.width then
              ∑ p ∈ (Set.toFinite (Set.univ : Set (C.G.toLayeredDigraph.Path
                  (⟨l0 + (step + 1), by have := C.hGd; omega⟩, ⟨cand, C.hGw ▸ hcW⟩)
                  (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, C.hGw ▸ hu⟩)))).toFinset,
                C.M.acceptCount C.input fAfter
                  (cont (pw + C.w (l0 + step + 1) cand + tailPathWeight C.wV p)) []
            else 0 := by
      intro m
      induction m with
      | zero =>
        intro _
        let st6 : DCState E SInit SEdge SWeight :=
          (C.params, (6, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, step, curV, C.width, pw),
            (bf, bw, bu, eh, ed, rt), C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
        have hact6 : C.M.action st6 = .nop := by
          simp only [st6, layeredDCQM_action, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
            lt_self_iff_false,
            ↓reduceIte]
        have hnxt6 : C.M.next (st6, none) =
            (C.params, (19, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, step, curV, C.width, pw),
              (bf, bw, bu, eh, ed, rt), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
          simp only [st6, layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff,
            lt_self_iff_false,
            ↓reduceIte]
        have hSz6 := C.sz 6 l0 s k cK sK nc ns v u sc ss step curV C.width pw bw ed rt bf bu eh
          C.B.defaultEdge C.B.defaultWeight (by omega) hl0.le hs.le (by omega) hcK hsK hnc hns
          hv.le hu.le hsc.le hss_le (by omega) hcv.le le_rfl hpw_le hbw hed hrt C.hDefEd C.hDefW
        obtain ⟨hBR, hAR⟩ := C.rejRun (C.tEd + C.tW + 3 + fStep) l0 s k cK sK nc ns v u sc ss step
          curV C.width pw bw ed rt bf bu eh hl0.le hs.le (by omega) hcK hsK hnc hns hv.le hu.le
          hsc.le hss_le (by omega) hcv.le le_rfl hpw_le hbw hed hrt
        rw [show 0 + (C.tEd + C.tW + 5) + fStep = (C.tEd + C.tW + 3 + fStep + 1) + 1 by omega]
        refine ⟨.nop hSz6 hact6 (by simpa [st6, Nat.sub_zero, hnxt6] using hBR), ?_⟩
        simp only [Nat.sub_zero]
        change C.M.acceptCount C.input _ st6 [] = _
        rw [StackNondetQM.acceptCount_succ, hact6]; dsimp only
        rw [hnxt6, hAR]; simp
      | succ m ihm =>
        intro hm
        set c0 := C.width - (m + 1)
        have hc0_lt : c0 < C.width := by omega
        have hc0_succ : c0 + 1 = C.width - m := by omega
        let st6 : DCState E SInit SEdge SWeight :=
          (C.params, (6, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, step, curV, c0, pw),
            (bf, bw, bu, eh, ed, rt), C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
        have hact6 : C.M.action st6 = .branch := by
          simp only [st6, layeredDCQM_action, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hc0_lt,
            ↓reduceIte]
        have hSz6 := C.sz 6 l0 s k cK sK nc ns v u sc ss step curV c0 pw bw ed rt bf bu eh
          C.B.defaultEdge C.B.defaultWeight (by omega) hl0.le hs.le (by omega) hcK hsK hnc hns
          hv.le hu.le hsc.le hss_le (by omega) hcv.le hc0_lt.le hpw_le hbw hed hrt C.hDefEd C.hDefW
        have hnxtF : C.M.next (st6, some false) =
            (C.params, (6, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, step, curV, C.width - m, pw),
              (bf, bw, bu, eh, ed, rt), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
          simp only [st6, layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hc0_lt, hc0_succ,
            Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
        have hnxtT : C.M.next (st6, some true) =
            (C.params, (16, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, step, curV, c0, pw),
              (bf, bw, bu, eh, ed, 0), C.B.initState,
              C.B.startEdge (C.env, l0 + step, curV, c0), C.B.defaultWeight) := by
          simp only [st6, layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hc0_lt,
            ↓reduceIte]
        obtain ⟨hBF, hAF⟩ := ihm (by omega)
        obtain ⟨se1, hse1, hans1⟩ := C.hEdRun (l0 + step) (by omega) curV hcv c0 hc0_lt
        have hDoneE := hse1.done_eq_true
        have hT_res :
            C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (m + (C.tEd + C.tW + 5) + fStep)
              (C.params, (16, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, step, curV, c0, pw),
                (bf, bw, bu, eh, ed, 0), C.B.initState,
                C.B.startEdge (C.env, l0 + step, curV, c0), C.B.defaultWeight) [] ∧
            C.M.acceptCount C.input (m + (C.tEd + C.tW + 5) + fStep)
              (C.params, (16, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, step, curV, c0, pw),
                (bf, bw, bu, eh, ed, 0), C.B.initState,
                C.B.startEdge (C.env, l0 + step, curV, c0), C.B.defaultWeight) [] =
              if C.G.edge (l0 + step) curV c0 = true then
                ∑ p ∈ (Set.toFinite (Set.univ : Set (C.G.toLayeredDigraph.Path
                    (⟨l0 + (step + 1), by have := C.hGd; omega⟩, ⟨c0, C.hGw ▸ hc0_lt⟩)
                    (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, C.hGw ▸ hu⟩)))).toFinset,
                  C.M.acceptCount C.input fAfter
                    (cont (pw + C.w (l0 + step + 1) c0 + tailPathWeight C.wV p)) []
              else 0 := by
          by_cases hedge : C.G.edge (l0 + step) curV c0 = true
          · have hnxt16 : C.M.next ((C.params, (16, l0, s, k, cK, sK, nc, ns),
                (v, u, sc, ss, step, curV, c0, pw), (bf, bw, bu, eh, ed, 0),
                C.B.initState, se1, C.B.defaultWeight), none) =
                (C.params, (17, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, step, curV, c0, pw),
                  (bf, bw, bu, eh, ed, 2), C.B.initState, C.B.defaultEdge,
                  C.B.startWeight (C.env, l0 + step + 1, c0)) := by
              simp only [layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hDoneE, hans1,
                hedge, ↓reduceIte]
            obtain ⟨sw1, hsw1, hwans1⟩ := C.hWRun (l0 + step + 1) (by omega) c0 hc0_lt
            have hDoneW := hsw1.done_eq_true
            have hnxt17 : C.M.next ((C.params, (17, l0, s, k, cK, sK, nc, ns),
                (v, u, sc, ss, step, curV, c0, pw), (bf, bw, bu, eh, ed, 2),
                C.B.initState, C.B.defaultEdge, sw1), none) =
                (C.params, (5, l0, s, k, cK, sK, nc, ns),
                  (v, u, sc, ss, step + 1, c0, 0, pw + C.w (l0 + step + 1) c0),
                  (bf, bw, bu, eh, ed, 2), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
              simp only [layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hDoneW, hwans1,
                ↓reduceIte]
            have hpw1 : pw + C.w (l0 + step + 1) c0 ≤ (step + 1) * C.Wmax := by
              have := C.hWle (l0 + step + 1) (by omega) c0 hc0_lt
              have : (step + 1) * C.Wmax = step * C.Wmax + C.Wmax := by ring
              omega
            have hedgeC : C.G.toLayeredDigraph.Adj
                (⟨l0 + step, by have := C.hGd; omega⟩, ⟨curV, C.hGw ▸ hcv⟩)
                (⟨l0 + (step + 1), by have := C.hGd; omega⟩, ⟨c0, C.hGw ▸ hc0_lt⟩) :=
              ⟨by change l0 + (step + 1) = l0 + step + 1; omega, hedge⟩
            have hCont' : ∀ p : C.G.toLayeredDigraph.Path
                (⟨l0 + (step + 1), by have := C.hGd; omega⟩, ⟨c0, C.hGw ▸ hc0_lt⟩)
                (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, C.hGw ▸ hu⟩),
                C.M.BoundedExec C.encS C.input C.Smax C.PosMax false fAfter
                  (cont (pw + C.w (l0 + step + 1) c0 + tailPathWeight C.wV p)) [] := by
              intro p
              have h := hCont ((LayeredDigraph.Path.ofAdj hedgeC).comp p)
              rw [hconsW hedgeC p] at h
              have hadd : C.w (l0 + (step + 1)) c0 = C.w (l0 + step + 1) c0 := by
                rw [Nat.add_assoc]
              dsimp only [wV] at h
              rw [hadd, ← add_assoc] at h
              exact h
            obtain ⟨hB5', hA5'⟩ := ih l0 s k cK sK nc ns v u sc ss (step + 1) c0
              (pw + C.w (l0 + step + 1) c0) bw ed 2 bf bu eh fAfter hl0 hs hk (by omega)
              hcK hsK hnc hns hv hu hsc hss hc0_lt hpw1 hbw hed (by omega) hCont'
            obtain ⟨hBW, hAW⟩ := weightSub_run C.B (params := C.params) hsw1
              (fun sw hsw => C.sz 17 l0 s k cK sK nc ns v u sc ss step curV c0 pw bw ed 2 bf bu eh
                C.B.defaultEdge sw (by omega) hl0.le hs.le (by omega) hcK hsK hnc hns hv.le hu.le
                hsc.le hss_le (by omega) hcv.le hc0_lt.le hpw_le hbw hed (by omega) C.hDefEd hsw)
              (by rw [hnxt17]; exact hB5')
            obtain ⟨hBE, hAE⟩ := edgeSub_run C.B (params := C.params) hse1
              (fun se hse => C.sz 16 l0 s k cK sK nc ns v u sc ss step curV c0 pw bw ed 0 bf bu eh
                se C.B.defaultWeight (by omega) hl0.le hs.le (by omega) hcK hsK hnc hns hv.le hu.le
                hsc.le hss_le (by omega) hcv.le hc0_lt.le hpw_le hbw hed (by omega) hse C.hDefW)
              (by rw [hnxt16]; exact hBW)
            have hleF : C.tEd + 1 + (C.tW + 1 + fStep) ≤ m + (C.tEd + C.tW + 5) + fStep := by omega
            refine ⟨hBE.mono_fuel hleF, ?_⟩
            rw [hBE.acceptCount_eq_of_le hleF, hAE, hnxt16, hAW, hnxt17, hA5']
            simp only [hedge, ↓reduceIte]; rfl
          · have hEfalse : C.G.edge (l0 + step) curV c0 = false := Bool.eq_false_iff.mpr hedge
            have hnxt16 : C.M.next ((C.params, (16, l0, s, k, cK, sK, nc, ns),
                (v, u, sc, ss, step, curV, c0, pw), (bf, bw, bu, eh, ed, 0),
                C.B.initState, se1, C.B.defaultWeight), none) =
                (C.params, (19, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, step, curV, c0, pw),
                  (bf, bw, bu, eh, ed, 0), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
              simp only [layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hDoneE, hans1,
                hEfalse, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hBR, hAR⟩ := C.rejRun 0 l0 s k cK sK nc ns v u sc ss step curV c0 pw bw ed 0
              bf bu eh hl0.le hs.le (by omega) hcK hsK hnc hns hv.le hu.le hsc.le hss_le (by omega)
              hcv.le hc0_lt.le hpw_le hbw hed (by omega)
            obtain ⟨hBE, hAE⟩ := edgeSub_run C.B (params := C.params) hse1
              (fun se hse => C.sz 16 l0 s k cK sK nc ns v u sc ss step curV c0 pw bw ed 0 bf bu eh
                se C.B.defaultWeight (by omega) hl0.le hs.le (by omega) hcK hsK hnc hns hv.le hu.le
                hsc.le hss_le (by omega) hcv.le hc0_lt.le hpw_le hbw hed (by omega) hse C.hDefW)
              (by rw [hnxt16]; exact hBR)
            have hleF : C.tEd + 1 + 1 ≤ m + (C.tEd + C.tW + 5) + fStep := by omega
            refine ⟨hBE.mono_fuel hleF, ?_⟩
            rw [hBE.acceptCount_eq_of_le hleF, hAE, hnxt16, hAR]
            simp only [hEfalse, Bool.false_eq_true, ↓reduceIte]
        rw [show m + 1 + (C.tEd + C.tW + 5) + fStep = (m + (C.tEd + C.tW + 5) + fStep) + 1 by
          omega]
        refine ⟨.branch hSz6 hact6 (by rw [hnxtF]; exact hBF) (by rw [hnxtT]; exact hT_res.1), ?_⟩
        change C.M.acceptCount C.input _ st6 [] = _
        rw [StackNondetQM.acceptCount_succ, hact6]; dsimp only
        rw [hnxtF, hnxtT, hAF, hT_res.2]
        have hIco : Finset.Ico c0 C.width = insert c0 (Finset.Ico (C.width - m) C.width) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hc0_not : c0 ∉ Finset.Ico (C.width - m) C.width := by
          simp only [Finset.mem_Ico]; omega
        rw [hIco, Finset.filter_insert]
        by_cases hedge : C.G.edge (l0 + step) curV c0 = true
        · simp only [hedge, ↓reduceIte]
          rw [Finset.sum_insert (by simp [hc0_not])]
          simp only [hc0_lt, ↓reduceDIte]
          rw [Nat.add_comm]
        · have hEf : C.G.edge (l0 + step) curV c0 = false := Bool.eq_false_iff.mpr hedge
          simp only [hEf, Bool.false_eq_true, ↓reduceIte, add_zero]
    let st5 : DCState E SInit SEdge SWeight :=
      (C.params, (5, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, step, curV, 0, pw),
        (bf, bw, bu, eh, ed, rt), C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact5 : C.M.action st5 = .nop := by
      simp only [st5, layeredDCQM_action, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
    have hnxt5 : C.M.next (st5, none) =
        (C.params, (6, l0, s, k, cK, sK, nc, ns), (v, u, sc, ss, step, curV, 0, pw),
          (bf, bw, bu, eh, ed, rt), C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
      simp only [st5, layeredDCQM_next, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, hlt_sk, ↓reduceIte]
    have hSz5 := C.sz 5 l0 s k cK sK nc ns v u sc ss step curV 0 pw bw ed rt bf bu eh
      C.B.defaultEdge C.B.defaultWeight (by omega) hl0.le hs.le (by omega) hcK hsK hnc hns hv.le
      hu.le hsc.le hss_le (by omega) hcv.le (Nat.zero_le _) hpw_le hbw hed hrt C.hDefEd C.hDefW
    obtain ⟨hB6, hA6⟩ := hCandLoop C.width le_rfl
    simp only [Nat.sub_self] at hB6 hA6
    have hfeq : (rem + 1) * (C.width + C.tEd + C.tW + 6) + C.tEd + 4 + fAfter =
        (C.width + (C.tEd + C.tW + 5) + fStep) + 1 := by dsimp only [fStep]; ring
    rw [hfeq]
    refine ⟨.nop hSz5 hact5 (by rw [hnxt5]; exact hB6), ?_⟩
    change C.M.acceptCount C.input _ st5 [] = _
    rw [StackNondetQM.acceptCount_succ, hact5]; dsimp only
    rw [hnxt5, hA6]
    let PAll := (Set.toFinite (Set.univ : Set (C.G.toLayeredDigraph.Path
        (⟨l0 + step, by have := C.hGd; omega⟩, ⟨curV, C.hGw ▸ hcv⟩)
        (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, C.hGw ▸ hu⟩)))).toFinset
    let splitFirst (p : C.G.toLayeredDigraph.Path
        (⟨l0 + step, by have := C.hGd; omega⟩, ⟨curV, C.hGw ▸ hcv⟩)
        (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, C.hGw ▸ hu⟩)) : ℕ :=
      (p.vertexAtLayer (l0 + step + 1)).2.val
    have hmemMid : ∀ {a b c : Fin (C.G.depth + 1) × Fin C.G.width}
        (q1 : C.G.toLayeredDigraph.Path a b) (q2 : C.G.toLayeredDigraph.Path b c),
        b ∈ (q1.comp q2).vertices := by
      intro a b c q1 q2
      induction q2 with
      | nil =>
        simp only [LayeredDigraph.Path.comp, Quiver.Path.comp_nil]
        cases q1 <;> simp
      | cons q2' e ih2 =>
        simp only [LayeredDigraph.Path.comp, Quiver.Path.comp_cons, Quiver.Path.vertices_cons,
          List.concat_eq_append]
        exact List.mem_append_left _ ih2
    have hconsInj : ∀ {u v w₁ w₂ : Fin (C.G.depth + 1) × Fin C.G.width}
        {p₁ : C.G.toLayeredDigraph.Path u w₁} {p₂ : C.G.toLayeredDigraph.Path u w₂}
        {e₁ : @Quiver.Hom _ C.G.toLayeredDigraph.toQuiver w₁ v}
        {e₂ : @Quiver.Hom _ C.G.toLayeredDigraph.toQuiver w₂ v},
        p₁.cons e₁ = p₂.cons e₂ → ∃ h : w₁ = w₂, h ▸ p₁ = p₂ ∧ h ▸ e₁ = e₂ := by
      intro u v w₁ w₂ p₁ p₂ e₁ e₂ h; cases h; exact ⟨rfl, rfl, rfl⟩
    have hcompInj : ∀ {a b c : Fin (C.G.depth + 1) × Fin C.G.width}
        (q : C.G.toLayeredDigraph.Path a b) {p1 p2 : C.G.toLayeredDigraph.Path b c},
        q.comp p1 = q.comp p2 → p1 = p2 := by
      intro a b c q p1 p2 heq
      induction p1 with
      | nil =>
        cases p2 with
        | nil => rfl
        | cons r2 e2 =>
          have hlen := congrArg Quiver.Path.length heq
          simp only [LayeredDigraph.Path.comp, Quiver.Path.comp_nil, Quiver.Path.comp_cons,
            Quiver.Path.length_cons, Quiver.Path.length_comp] at hlen
          omega
      | @cons x1 _ r1 e1 ih1 =>
        cases p2 with
        | nil =>
          have hlen := congrArg Quiver.Path.length heq
          simp only [LayeredDigraph.Path.comp, Quiver.Path.comp_nil, Quiver.Path.comp_cons,
            Quiver.Path.length_cons, Quiver.Path.length_comp] at hlen
          omega
        | @cons x2 _ r2 e2 =>
          simp only [LayeredDigraph.Path.comp, Quiver.Path.comp_cons] at heq
          obtain ⟨rfl, hp, rfl⟩ := hconsInj heq
          congr 1
          exact ih1 hp
    have hpart := Finset.sum_fiberwise_of_maps_to (s := PAll)
      (t := (Finset.Ico 0 C.width).filter (fun c => C.G.edge (l0 + step) curV c))
      (g := splitFirst)
      (f := fun p => C.M.acceptCount C.input fAfter (cont (pw + tailPathWeight C.wV p)) [])
      (fun p _ => by
        obtain ⟨z, q1, q2, rfl, hzL⟩ :=
          p.exists_eq_comp_of_layer (k := l0 + step + 1) (by change l0 + step ≤ _; omega)
            (by change _ ≤ l0 + k; omega)
        change z.1.val = l0 + step + 1 at hzL
        have hzAt : (q1.comp q2).vertexAtLayer (l0 + step + 1) = z :=
          LayeredDigraph.Path.vertexAtLayer_eq _ (hmemMid q1 q2) hzL
        have hq1_adj : C.G.toLayeredDigraph.Adj
            (⟨l0 + step, by have := C.hGd; omega⟩, ⟨curV, C.hGw ▸ hcv⟩) z := by
          cases q1 with
          | nil => exact absurd hzL (by dsimp only; omega)
          | @cons z0 _ r0 e0 =>
            have hr0 : r0.length = 0 := by
              have h1 := LayeredDigraph.Path.layer_end (G := C.G.toLayeredDigraph) r0
              have h2 := e0.down.1
              change z0.1.val = l0 + step + r0.length at h1
              change z.1.val = z0.1.val + 1 at h2; omega
            exact (Quiver.Path.eq_of_length_zero r0 hr0) ▸ e0.down
        simp only [splitFirst, hzAt, Finset.mem_filter, Finset.mem_Ico, Nat.zero_le, true_and]
        exact ⟨C.hGw ▸ z.2.isLt, hq1_adj.2⟩)
    rw [← hpart]
    refine Finset.sum_congr rfl fun cand hcand => ?_
    simp only [Finset.mem_filter, Finset.mem_Ico, Nat.zero_le, true_and] at hcand
    simp only [hcand.1, ↓reduceDIte]
    have hedgeC : C.G.toLayeredDigraph.Adj
        (⟨l0 + step, by have := C.hGd; omega⟩, ⟨curV, C.hGw ▸ hcv⟩)
        (⟨l0 + (step + 1), by have := C.hGd; omega⟩, ⟨cand, C.hGw ▸ hcand.1⟩) :=
      ⟨by change l0 + (step + 1) = l0 + step + 1; omega, hcand.2⟩
    refine Finset.sum_bij (fun p _ => (LayeredDigraph.Path.ofAdj hedgeC).comp p)
      (fun p _ => ?_) (fun p1 _ p2 _ heq => ?_) (fun p hp => ?_) (fun p _ => ?_)
    · simp only [Finset.mem_filter, PAll, Set.Finite.mem_toFinset, Set.mem_univ, true_and,
        splitFirst]
      have hmem := hmemMid (LayeredDigraph.Path.ofAdj hedgeC) p
      have hEq := LayeredDigraph.Path.vertexAtLayer_eq
        ((LayeredDigraph.Path.ofAdj hedgeC).comp p) hmem
        (by change l0 + (step + 1) = l0 + step + 1; omega)
      rw [hEq]
    · exact hcompInj _ heq
    · simp only [Finset.mem_filter, PAll, Set.Finite.mem_toFinset, Set.mem_univ, true_and,
        splitFirst] at hp
      have hls1 : l0 + (step + 1) < C.G.depth + 1 := by have := C.hGd; omega
      obtain ⟨z, q1, q2, rfl, hzL⟩ :=
        p.exists_eq_comp_of_layer (k := l0 + step + 1) (by change l0 + step ≤ _; omega)
          (by change _ ≤ l0 + k; omega)
      change z.1.val = l0 + step + 1 at hzL
      have hzAt : (q1.comp q2).vertexAtLayer (l0 + step + 1) = z :=
        LayeredDigraph.Path.vertexAtLayer_eq _ (hmemMid q1 q2) hzL
      rw [hzAt] at hp
      have hzEq : z = (⟨l0 + (step + 1), hls1⟩, ⟨cand, C.hGw ▸ hcand.1⟩) :=
        Prod.ext (Fin.ext (by omega)) (Fin.ext hp)
      subst hzEq
      have hq1_eq : q1 = LayeredDigraph.Path.ofAdj hedgeC :=
        LayeredDigraph.Path.eq_of_layer_le_succ
          (by simp [RectLayeredDigraph.toLayeredDigraph_layer]; omega) q1 _
      exact ⟨q2, by simp, by rw [hq1_eq]⟩
    · rw [hconsW hedgeC p]
      dsimp only [wV]
      have hadd : C.w (l0 + (step + 1)) cand = C.w (l0 + step + 1) cand := by rw [Nat.add_assoc]
      rw [hadd, add_assoc]

/-- Lemma B: Phase 4 (`u`-loop) — dead branches return `0` and the unique live branch enters
Phase 11 with the exact `bestTriplePrefix`. -/
theorem uLoop (l0 s k v : ℕ) (hl0 : l0 < C.depth) (hs : s < C.width)
    (hk : l0 + k + 1 ≤ C.depth) (hv : v < C.width)
    (hIsoK : ∀ u (hu : u < C.G.width),
      IsMinIsolatingPair C.G.toLayeredDigraph C.wV
        (⟨l0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
        (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, hu⟩))
    (nc ns ed : ℕ) (eh : Bool) (hnc : nc ≤ C.width) (hns : ns ≤ C.width * (C.depth * C.Wmax))
    (hed : ed ≤ C.depth * C.Wmax) (fPh11 : ℕ)
    (hPh11 : let t := bestTriplePrefix C.G C.w l0 s k v C.width
      C.M.BoundedExec C.encS C.input C.Smax C.PosMax false fPh11
        (C.params, (11, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
          nc, ns), (v, C.width, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
          0, 0, 0, 0), (t.1, t.2.1, t.2.2, eh, ed, 0),
          C.B.initState, C.B.defaultEdge, C.B.defaultWeight) []) :
    ∀ (remU : ℕ) (_ : remU ≤ C.width) (sc ss bw rt : ℕ) (bf bu : Bool),
      let u := C.width - remU
      sc ≤ layerReachPrefix C.G C.w l0 s k u →
      (sc = layerReachPrefix C.G C.w l0 s k u → layerSumPrefix C.G C.w l0 s k u ≤ ss) →
      ss ≤ u * (k * C.Wmax) →
      (sc = layerReachPrefix C.G C.w l0 s k u → ss = layerSumPrefix C.G C.w l0 s k u →
        (bf, bw, bu) = bestTriplePrefix C.G C.w l0 s k v u) →
      bw ≤ C.depth * C.Wmax → rt ≤ 5 →
      C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (remU * (C.fPath + 3) + 3 + fPh11)
        (C.params, (4, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
          nc, ns), (v, u, sc, ss, 0, 0, 0, 0), (bf, bw, bu, eh, ed, rt),
          C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] ∧
      ((sc < layerReachPrefix C.G C.w l0 s k u ∨
          (sc = layerReachPrefix C.G C.w l0 s k u ∧ layerSumPrefix C.G C.w l0 s k u < ss)) →
        C.M.acceptCount C.input (remU * (C.fPath + 3) + 3 + fPh11)
          (C.params, (4, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
            nc, ns), (v, u, sc, ss, 0, 0, 0, 0), (bf, bw, bu, eh, ed, rt),
            C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] = 0) ∧
      ((sc = layerReachPrefix C.G C.w l0 s k u ∧ ss = layerSumPrefix C.G C.w l0 s k u) →
        C.M.acceptCount C.input (remU * (C.fPath + 3) + 3 + fPh11)
          (C.params, (4, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
            nc, ns), (v, u, sc, ss, 0, 0, 0, 0), (bf, bw, bu, eh, ed, rt),
            C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] =
          C.M.acceptCount C.input fPh11
            (C.params, (11, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
              nc, ns), (v, C.width, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
              0, 0, 0, 0),
              let t := bestTriplePrefix C.G C.w l0 s k v C.width
              (t.1, t.2.1, t.2.2, eh, ed, 0),
              C.B.initState, C.B.defaultEdge, C.B.defaultWeight) []) := by
  classical
  have hcK_le : layerReachCount C.G C.w l0 s k ≤ C.width :=
    C.hGw ▸ C.reachPref_le l0 s k C.G.width
  have hsK_le : layerDistSum C.G C.w l0 s k ≤ C.width * (C.depth * C.Wmax) := by
    have h1 := C.sumPref_le (l0 := l0) (s := s) (k := k) (m := C.width) (by omega) hs le_rfl
    have h2 : C.width * (k * C.Wmax) ≤ C.width * (C.depth * C.Wmax) :=
      Nat.mul_le_mul_left C.width (Nat.mul_le_mul_right C.Wmax (by omega))
    simpa [layerDistSum_eq, C.hGw] using h1.trans h2
  intro remU
  induction remU with
  | zero =>
    dsimp only
    intro _ sc ss bw rt bf bu hsc hss_ge hss_le hbt hbw hrt
    simp only [Nat.sub_zero] at hsc hss_ge hss_le hbt ⊢
    let st4 : DCState E SInit SEdge SWeight :=
      (C.params, (4, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
        nc, ns), (v, C.width, sc, ss, 0, 0, 0, 0), (bf, bw, bu, eh, ed, rt),
        C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact4 : C.M.action st4 = .nop := by simp [st4, layeredDCQM_action]
    have hscW : sc ≤ C.width := hsc.trans (C.reachPref_le l0 s k C.width)
    have hssW : ss ≤ C.width * (C.depth * C.Wmax) :=
      hss_le.trans (Nat.mul_le_mul_left C.width (Nat.mul_le_mul_right C.Wmax (by omega)))
    have hSz4 := C.sz 4 l0 s k (layerReachCount C.G C.w l0 s k) (layerDistSum C.G C.w l0 s k)
      nc ns v C.width sc ss 0 0 0 0 bw ed rt bf bu eh C.B.defaultEdge C.B.defaultWeight
      (by omega) hl0.le hs.le (by omega) hcK_le hsK_le hnc hns hv.le le_rfl hscW hssW
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hbw hed hrt C.hDefEd C.hDefW
    have hrEq : layerReachPrefix C.G C.w l0 s k C.width = layerReachCount C.G C.w l0 s k := by
      simp [layerReachCount_eq, C.hGw]
    have hsEq : layerSumPrefix C.G C.w l0 s k C.width = layerDistSum C.G C.w l0 s k := by
      simp [layerDistSum_eq, C.hGw]
    by_cases hmatch : sc = layerReachCount C.G C.w l0 s k ∧ ss = layerDistSum C.G C.w l0 s k
    · rcases hmatch with ⟨rfl, rfl⟩
      have hbtW : (bf, bw, bu) = bestTriplePrefix C.G C.w l0 s k v C.width :=
        hbt hrEq.symm hsEq.symm
      have hnxt4 : C.M.next (st4, none) =
          (C.params, (11, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
            nc, ns), (v, C.width, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
            0, 0, 0, 0),
            let t := bestTriplePrefix C.G C.w l0 s k v C.width
            (t.1, t.2.1, t.2.2, eh, ed, 0),
            C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
        simp only [st4, layeredDCQM_next, lt_self_iff_false, ↓reduceIte, and_self,
          OfNat.ofNat_ne_zero, Nat.reduceEqDiff]
        rw [show bf = (bestTriplePrefix C.G C.w l0 s k v C.width).1 by rw [← hbtW],
          show bw = (bestTriplePrefix C.G C.w l0 s k v C.width).2.1 by rw [← hbtW],
          show bu = (bestTriplePrefix C.G C.w l0 s k v C.width).2.2 by rw [← hbtW]]
      have hB : C.M.BoundedExec C.encS C.input C.Smax C.PosMax false (fPh11 + 1) st4 [] :=
        .nop hSz4 hact4 (by rw [hnxt4]; exact hPh11)
      have hle : fPh11 + 1 ≤ 0 * (C.fPath + 3) + 3 + fPh11 := by omega
      refine ⟨hB.mono_fuel hle, fun hdead => by rw [hrEq, hsEq] at hdead; omega, fun _ => ?_⟩
      change C.M.acceptCount C.input _ st4 [] = _
      rw [hB.acceptCount_eq_of_le hle]
      simp [StackNondetQM.acceptCount_succ, hact4, hnxt4]
    · have hnxt4 : C.M.next (st4, none) =
          (C.params, (19, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
            nc, ns), (v, C.width, sc, ss, 0, 0, 0, 0), (bf, bw, bu, eh, ed, rt),
            C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
        simp [st4, layeredDCQM_next, hmatch]
      obtain ⟨hBR, hAR⟩ := C.rejRun (1 + fPh11) l0 s k (layerReachCount C.G C.w l0 s k)
        (layerDistSum C.G C.w l0 s k) nc ns v C.width sc ss 0 0 0 0 bw ed rt bf bu eh
        hl0.le hs.le (by omega) hcK_le hsK_le hnc hns hv.le le_rfl hscW hssW
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hbw hed hrt
      rw [show 0 * (C.fPath + 3) + 3 + fPh11 = (1 + fPh11 + 1) + 1 by omega]
      refine ⟨.nop hSz4 hact4 (by rw [hnxt4]; exact hBR),
        fun _ => by
          change C.M.acceptCount C.input _ st4 [] = 0
          rw [StackNondetQM.acceptCount_succ, hact4]; dsimp only
          rw [hnxt4, hAR],
        fun ⟨h1, h2⟩ => absurd ⟨hrEq ▸ h1, hsEq ▸ h2⟩ hmatch⟩
  | succ remU ihU =>
    dsimp only
    intro hrem sc ss bw rt bf bu hsc hss_ge hss_le hbt hbw hrt
    set u := C.width - (remU + 1)
    have hu_lt : u < C.width := by omega
    have hu_succ : u + 1 = C.width - remU := by omega
    let st4 : DCState E SInit SEdge SWeight :=
      (C.params, (4, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
        nc, ns), (v, u, sc, ss, 0, 0, 0, 0), (bf, bw, bu, eh, ed, rt),
        C.B.initState, C.B.defaultEdge, C.B.defaultWeight)
    have hact4 : C.M.action st4 = .branch := by simp [st4, layeredDCQM_action, hu_lt]
    have hscW : sc ≤ C.width := hsc.trans ((C.reachPref_le l0 s k u).trans hu_lt.le)
    have hscLt : sc < C.width := lt_of_le_of_lt (hsc.trans (C.reachPref_le l0 s k u)) hu_lt
    have hssW : ss ≤ C.width * (C.depth * C.Wmax) :=
      hss_le.trans (Nat.mul_le_mul hu_lt.le (Nat.mul_le_mul_right C.Wmax (by omega)))
    have hss_add : ss + k * C.Wmax ≤ C.width * (C.depth * C.Wmax) := by
      have h1 : u * (k * C.Wmax) + k * C.Wmax = (u + 1) * (k * C.Wmax) := by ring
      have h2 : (u + 1) * (k * C.Wmax) ≤ C.width * (C.depth * C.Wmax) :=
        Nat.mul_le_mul hu_lt (Nat.mul_le_mul_right C.Wmax (by omega))
      omega
    have hSz4 := C.sz 4 l0 s k (layerReachCount C.G C.w l0 s k) (layerDistSum C.G C.w l0 s k)
      nc ns v u sc ss 0 0 0 0 bw ed rt bf bu eh C.B.defaultEdge C.B.defaultWeight
      (by omega) hl0.le hs.le (by omega) hcK_le hsK_le hnc hns hv.le hu_lt.le hscW hssW
      (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) hbw hed hrt C.hDefEd C.hDefW
    have hnxtF : C.M.next (st4, some false) =
        (C.params, (4, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
          nc, ns), (v, C.width - remU, sc, ss, 0, 0, 0, 0), (bf, bw, bu, eh, ed, rt),
          C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
      simp [st4, layeredDCQM_next, hu_lt, hu_succ]
    have hnxtT : C.M.next (st4, some true) =
        (C.params, (5, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
          nc, ns), (v, u, sc, ss, 0, s, 0, 0), (bf, bw, bu, eh, ed, rt),
          C.B.initState, C.B.defaultEdge, C.B.defaultWeight) := by
      simp [st4, layeredDCQM_next, hu_lt]
    have hRsucc := layerReachPrefix_succ C.G C.w l0 s k u
    have hSsucc := layerSumPrefix_succ C.G C.w l0 s k u
    have hBsucc := bestTriplePrefix_succ C.G C.w l0 s k v u
    have hss_le1 : ss ≤ (u + 1) * (k * C.Wmax) :=
      hss_le.trans (Nat.mul_le_mul_right _ (Nat.le_succ u))
    let fNext := remU * (C.fPath + 3) + 3 + fPh11
    -- Branch 0 (`guessReach = false`)
    have hF_raw := ihU (by omega) sc ss bw rt bf bu
      (by rw [← hu_succ, hRsucc]; split_ifs <;> omega)
      (fun heq => by
        rw [← hu_succ, hRsucc] at heq; rw [← hu_succ, hSsucc]
        cases hlm : layerMinDist C.G C.w l0 s k u with
        | none =>
          simp only [hlm, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            Option.getD_none, add_zero] at heq ⊢
          exact hss_ge heq
        | some d => simp only [hlm, Option.isSome_some, ↓reduceIte] at heq; omega)
      (by rw [← hu_succ]; exact hss_le1)
      (fun heq1 heq2 => by
        rw [← hu_succ, hRsucc] at heq1; rw [← hu_succ, hSsucc] at heq2; rw [← hu_succ, hBsucc]
        cases hlm : layerMinDist C.G C.w l0 s k u with
        | none =>
          simp only [hlm, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
            Option.getD_none, add_zero] at heq1 heq2 ⊢
          split_ifs <;> exact hbt heq1 heq2
        | some d => simp only [hlm, Option.isSome_some, ↓reduceIte] at heq1; omega)
      hbw hrt
    -- Branch 1 (`guessReach = true`) via `pathGuess`
    have hContT : ∀ p : C.G.toLayeredDigraph.Path
        (⟨l0 + 0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
        (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, C.hGw ▸ hu_lt⟩),
        let totW := 0 + tailPathWeight C.wV p
        let nb := if C.G.edge (l0 + k) u v then updateBest (bf, bw, bu) totW else (bf, bw, bu)
        C.M.BoundedExec C.encS C.input C.Smax C.PosMax false fNext
          (C.params, (4, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
            nc, ns), (v, u + 1, sc + 1, ss + totW, 0, 0, 0, 0),
            (nb.1, nb.2.1, nb.2.2, eh, ed, 1),
            C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] := by
      intro p
      have hne : layerMinDist C.G C.w l0 s k u ≠ none := fun hnone =>
        ((layerMinDist_eq_none_iff C.G C.w (C.hGw ▸ hs) (by have := C.hGd; omega)
          (C.hGw ▸ hu_lt)).mp hnone).false p
      obtain ⟨d, hdu⟩ := Option.ne_none_iff_exists'.mp hne
      have hdle : d ≤ tailPathWeight C.wV p :=
        ((layerMinDist_eq_some_iff C.G C.w (C.hGw ▸ hs) k (by have := C.hGd; omega) u
          (C.hGw ▸ hu_lt) d).mp hdu).2 p
      have hplen : p.length = k := by
        have := p.layer_end; change l0 + k = l0 + 0 + p.length at this; omega
      have htot : tailPathWeight C.wV p ≤ k * C.Wmax :=
        (C.tailPathWeight_le_mul_Wmax p).trans (by rw [hplen])
      let nb := if C.G.edge (l0 + k) u v then updateBest (bf, bw, bu) (0 + tailPathWeight C.wV p)
        else (bf, bw, bu)
      have hbw' : nb.2.1 ≤ C.depth * C.Wmax := by
        have htotD : tailPathWeight C.wV p ≤ C.depth * C.Wmax :=
          htot.trans (Nat.mul_le_mul_right C.Wmax (by omega))
        simp only [nb, updateBest_eq]
        split_ifs <;> simp <;> omega
      have hss1 : ss + (0 + tailPathWeight C.wV p) ≤ (u + 1) * (k * C.Wmax) := by
        have : (u + 1) * (k * C.Wmax) = u * (k * C.Wmax) + k * C.Wmax := by ring
        omega
      have hres := ihU (by omega) (sc + 1) (ss + (0 + tailPathWeight C.wV p)) nb.2.1 1 nb.1 nb.2.2
        (by rw [← hu_succ, hRsucc, hdu]; simp; omega)
        (fun heq => by
          rw [← hu_succ, hRsucc, hdu] at heq
          simp only [Option.isSome_some, ↓reduceIte, Nat.add_right_cancel_iff] at heq
          rw [← hu_succ, hSsucc, hdu]; simp; have := hss_ge heq; omega)
        (by rw [← hu_succ]; exact hss1)
        (fun heq1 heq2 => by
          rw [← hu_succ, hRsucc, hdu] at heq1
          simp only [Option.isSome_some, ↓reduceIte, Nat.add_right_cancel_iff] at heq1
          rw [← hu_succ, hSsucc, hdu] at heq2
          simp only [Option.getD_some] at heq2
          have hge := hss_ge heq1
          have hssEq : ss = layerSumPrefix C.G C.w l0 s k u := by omega
          have htotEq : 0 + tailPathWeight C.wV p = d := by omega
          dsimp only [nb]
          rw [← hu_succ, hBsucc, hdu, ← hbt heq1 hssEq, htotEq])
        hbw' (by omega)
      rw [← hu_succ] at hres
      exact hres.1
    obtain ⟨hBT, hAT⟩ := C.pathGuess k l0 s k (layerReachCount C.G C.w l0 s k)
      (layerDistSum C.G C.w l0 s k) nc ns v u sc ss 0 s 0 bw ed rt bf bu eh fNext
      hl0 hs hk (zero_add k) hcK_le hsK_le hnc hns hv hu_lt hscLt hss_add hs
      (Nat.zero_le _) hbw hed hrt hContT
    have hlePath : k * (C.width + C.tEd + C.tW + 6) + C.tEd + 4 + fNext ≤
        C.fPath + 2 + fNext := by
      have hm := Nat.mul_le_mul_right (C.width + C.tEd + C.tW + 6) (by omega : k ≤ C.depth + 1)
      dsimp only [fPath]; omega
    have hleF : fNext ≤ C.fPath + 2 + fNext := by omega
    have hfeq : (remU + 1) * (C.fPath + 3) + 3 + fPh11 = (C.fPath + 2 + fNext) + 1 := by
      dsimp only [fNext]; ring
    rw [hfeq]
    refine ⟨.branch hSz4 hact4 (by rw [hnxtF]; exact hF_raw.1.mono_fuel hleF)
      (by rw [hnxtT]; exact hBT.mono_fuel hlePath), ?_, ?_⟩
    · intro hdead
      change C.M.acceptCount C.input _ st4 [] = 0
      rw [StackNondetQM.acceptCount_succ, hact4]; dsimp only
      rw [hnxtF, hnxtT, hF_raw.1.acceptCount_eq_of_le hleF, hBT.acceptCount_eq_of_le hlePath, hAT]
      have hF0 : C.M.acceptCount C.input fNext
          (C.params, (4, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
            nc, ns), (v, C.width - remU, sc, ss, 0, 0, 0, 0), (bf, bw, bu, eh, ed, rt),
            C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] = 0 := by
        apply hF_raw.2.1
        rw [← hu_succ, hRsucc, hSsucc]
        cases layerMinDist C.G C.w l0 s k u <;> simp <;> omega
      rw [hF0, zero_add]
      refine Finset.sum_eq_zero fun p _ => ?_
      have hne : layerMinDist C.G C.w l0 s k u ≠ none := fun hnone =>
        ((layerMinDist_eq_none_iff C.G C.w (C.hGw ▸ hs) (by have := C.hGd; omega)
          (C.hGw ▸ hu_lt)).mp hnone).false p
      obtain ⟨d, hdu⟩ := Option.ne_none_iff_exists'.mp hne
      have hdle : d ≤ tailPathWeight C.wV p :=
        ((layerMinDist_eq_some_iff C.G C.w (C.hGw ▸ hs) k (by have := C.hGd; omega) u
          (C.hGw ▸ hu_lt) d).mp hdu).2 p
      have hplen : p.length = k := by
        have := p.layer_end; change l0 + k = l0 + 0 + p.length at this; omega
      have htot : tailPathWeight C.wV p ≤ k * C.Wmax :=
        (C.tailPathWeight_le_mul_Wmax p).trans (by rw [hplen])
      let nb := if C.G.edge (l0 + k) u v then updateBest (bf, bw, bu) (0 + tailPathWeight C.wV p)
        else (bf, bw, bu)
      have hbw' : nb.2.1 ≤ C.depth * C.Wmax := by
        have htotD : tailPathWeight C.wV p ≤ C.depth * C.Wmax :=
          htot.trans (Nat.mul_le_mul_right C.Wmax (by omega))
        simp only [nb, updateBest_eq]; split_ifs <;> simp <;> omega
      have hss1 : ss + (0 + tailPathWeight C.wV p) ≤ (u + 1) * (k * C.Wmax) := by
        have : (u + 1) * (k * C.Wmax) = u * (k * C.Wmax) + k * C.Wmax := by ring
        omega
      have hres := ihU (by omega) (sc + 1) (ss + (0 + tailPathWeight C.wV p)) nb.2.1 1 nb.1 nb.2.2
        (by rw [← hu_succ, hRsucc, hdu]; simp; omega)
        (fun heq => by
          rw [← hu_succ, hRsucc, hdu] at heq
          simp only [Option.isSome_some, ↓reduceIte, Nat.add_right_cancel_iff] at heq
          rw [← hu_succ, hSsucc, hdu]; simp; have := hss_ge heq; omega)
        (by rw [← hu_succ]; exact hss1)
        (fun heq1 heq2 => by
          rw [← hu_succ, hRsucc, hdu] at heq1
          simp only [Option.isSome_some, ↓reduceIte, Nat.add_right_cancel_iff] at heq1
          rw [← hu_succ, hSsucc, hdu] at heq2
          simp only [Option.getD_some] at heq2
          have hge := hss_ge heq1
          have hssEq : ss = layerSumPrefix C.G C.w l0 s k u := by omega
          have htotEq : 0 + tailPathWeight C.wV p = d := by omega
          dsimp only [nb]
          rw [← hu_succ, hBsucc, hdu, ← hbt heq1 hssEq, htotEq])
        hbw' (by omega)
      rw [← hu_succ] at hres
      exact hres.2.1 (by rw [hRsucc, hSsucc, hdu]; simp; omega)
    · rintro ⟨hscEq, hssEq⟩
      change C.M.acceptCount C.input _ st4 [] = _
      rw [StackNondetQM.acceptCount_succ, hact4]; dsimp only
      rw [hnxtF, hnxtT, hF_raw.1.acceptCount_eq_of_le hleF, hBT.acceptCount_eq_of_le hlePath, hAT]
      cases hlm : layerMinDist C.G C.w l0 s k u with
      | none =>
        have hemp : (Set.toFinite (Set.univ : Set (C.G.toLayeredDigraph.Path
            (⟨l0 + 0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
            (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, C.hGw ▸ hu_lt⟩)))).toFinset = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p _
          exact ((layerMinDist_eq_none_iff C.G C.w (C.hGw ▸ hs) (by have := C.hGd; omega)
            (C.hGw ▸ hu_lt)).mp hlm).false p
        rw [hemp, Finset.sum_empty, add_zero]
        exact hF_raw.2.2 ⟨by rw [← hu_succ, hRsucc, hlm]; simpa using hscEq,
          by rw [← hu_succ, hSsucc, hlm]; simpa using hssEq⟩
      | some d =>
        have hF0 : C.M.acceptCount C.input fNext
            (C.params, (4, l0, s, k, layerReachCount C.G C.w l0 s k, layerDistSum C.G C.w l0 s k,
              nc, ns), (v, C.width - remU, sc, ss, 0, 0, 0, 0), (bf, bw, bu, eh, ed, rt),
              C.B.initState, C.B.defaultEdge, C.B.defaultWeight) [] = 0 :=
          hF_raw.2.1 (Or.inl (by rw [← hu_succ, hRsucc, hlm]; simp; omega))
        rw [hF0, zero_add]
        obtain ⟨⟨pStar, hpStar⟩, hpMin⟩ :=
          (layerMinDist_eq_some_iff C.G C.w (C.hGw ▸ hs) k (by have := C.hGd; omega) u
            (C.hGw ▸ hu_lt) d).mp hlm
        let pStar' : C.G.toLayeredDigraph.Path
            (⟨l0 + 0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
            (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, C.hGw ▸ hu_lt⟩) := pStar
        have hpStar' : tailPathWeight C.wV pStar' = d := hpStar
        have hpMin' : ∀ q : C.G.toLayeredDigraph.Path
            (⟨l0 + 0, by have := C.hGd; omega⟩, ⟨s, C.hGw ▸ hs⟩)
            (⟨l0 + k, by have := C.hGd; omega⟩, ⟨u, C.hGw ▸ hu_lt⟩),
            d ≤ tailPathWeight C.wV q := hpMin
        rw [Finset.sum_eq_single pStar']
        swap
        · intro p _ hne
          have hgt : d < tailPathWeight C.wV p := by
            have hle := hpMin' p
            by_contra hnot
            have heq : tailPathWeight C.wV p = d := by omega
            have hiso := (isMinIsolatingPair_tail_iff_internal C.wV _ _).mpr
              (hIsoK u (C.hGw ▸ hu_lt)) p pStar' (fun r => heq.symm ▸ hpMin' r)
              (fun r => hpStar'.symm ▸ hpMin' r)
            exact hne hiso
          have hplen : p.length = k := by
            have := p.layer_end; change l0 + k = l0 + 0 + p.length at this; omega
          have htot : tailPathWeight C.wV p ≤ k * C.Wmax :=
            (C.tailPathWeight_le_mul_Wmax p).trans (by rw [hplen])
          let nb := if C.G.edge (l0 + k) u v then
              updateBest (bf, bw, bu) (0 + tailPathWeight C.wV p)
            else (bf, bw, bu)
          have hbw' : nb.2.1 ≤ C.depth * C.Wmax := by
            have htotD : tailPathWeight C.wV p ≤ C.depth * C.Wmax :=
              htot.trans (Nat.mul_le_mul_right C.Wmax (by omega))
            simp only [nb, updateBest_eq]; split_ifs <;> first | omega | (simp; omega)
          have hss1 : ss + (0 + tailPathWeight C.wV p) ≤ (u + 1) * (k * C.Wmax) := by
            have : (u + 1) * (k * C.Wmax) = u * (k * C.Wmax) + k * C.Wmax := by ring
            omega
          have hres := ihU (by omega) (sc + 1) (ss + (0 + tailPathWeight C.wV p)) nb.2.1 1 nb.1
            nb.2.2 (by rw [← hu_succ, hRsucc, hlm]; simp; omega)
            (fun heq => by
              rw [← hu_succ, hRsucc, hlm] at heq; simp at heq
              rw [← hu_succ, hSsucc, hlm]; simp; omega)
            (by rw [← hu_succ]; exact hss1)
            (fun heq1 heq2 => by
              rw [← hu_succ, hRsucc, hlm] at heq1; simp at heq1
              rw [← hu_succ, hSsucc, hlm] at heq2; simp at heq2; omega)
            hbw' (by omega)
          rw [← hu_succ] at hres
          exact hres.2.1 (Or.inr ⟨by rw [hRsucc, hlm]; simp [hscEq],
            by rw [hSsucc, hlm]; simp; omega⟩)
        swap
        · intro hnot; exact absurd (by simp) hnot
        have hplen : pStar'.length = k := by
          have := pStar'.layer_end; change l0 + k = l0 + 0 + pStar'.length at this; omega
        have htot : d ≤ k * C.Wmax :=
          hpStar' ▸ (C.tailPathWeight_le_mul_Wmax pStar').trans (by rw [hplen])
        let nb := if C.G.edge (l0 + k) u v then
            updateBest (bf, bw, bu) (0 + tailPathWeight C.wV pStar')
          else (bf, bw, bu)
        have hbw' : nb.2.1 ≤ C.depth * C.Wmax := by
          have htotD : d ≤ C.depth * C.Wmax := htot.trans (Nat.mul_le_mul_right C.Wmax (by omega))
          simp only [nb, updateBest_eq, hpStar']; split_ifs <;> first | omega | (simp; omega)
        have hss1 : ss + (0 + tailPathWeight C.wV pStar') ≤ (u + 1) * (k * C.Wmax) := by
          have : (u + 1) * (k * C.Wmax) = u * (k * C.Wmax) + k * C.Wmax := by ring
          rw [hpStar']; omega
        have hres := ihU (by omega) (sc + 1) (ss + (0 + tailPathWeight C.wV pStar')) nb.2.1 1 nb.1
          nb.2.2 (by rw [← hu_succ, hRsucc, hlm]; simp [hscEq])
          (fun _ => by rw [← hu_succ, hSsucc, hlm, hpStar']; simp [hssEq])
          (by rw [← hu_succ]; exact hss1)
          (fun _ _ => by
            dsimp only [nb]
            rw [← hu_succ, hBsucc, hlm, ← hbt hscEq hssEq, hpStar']; simp)
          hbw' (by omega)
        rw [← hu_succ] at hres
        exact hres.2.2 ⟨by rw [hRsucc, hlm]; simp [hscEq],
          by rw [hSsucc, hlm, hpStar']; simp [hssEq]⟩


end DCValidCtx

end LayeredDCProof

end Papers.arxiv_2512_09374
