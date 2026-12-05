module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Nakashima, Yutaro
   Yamaguchi, Shunsuke Inenaga, "LZBE: an LZ-style compressor supporting $O(\log n)$-time random
   access", arXiv:2506.20107, https://arxiv.org/abs/2506.20107. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20107.IBST
public import Papers.arxiv_2506_20107.SymCPD
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# `O(z_se)`-Space, `O(log n)`-Time Random Access on LZSE Factorizations

This module formalizes Section 5.2 (`lem:heavy_skip`, Algorithm 1, and `thm:LZSE_random_access`,
`main.tex:454-457, 523-658`):
- `HeavyPathIndex` & `HeavyPathIndex.build_and_skip_spec` (**Lemma `lem:heavy_skip`**): for any
  heavy path `P = (F_{i_0}, ..., F_{i_{ℓ-1}})`, builds an `O(ℓ)`-space, `O(ℓ)`-time IBST with hints
  over the nonempty exit intervals among `[L_0, L_1), ..., [L_{ℓ-1}, R_{ℓ-1}), ..., [R_1, R_0)`,
  locating the exit position `(j_e, r_e)` and exit interval `I` in
  `≤ 4 + Nat.log 2 (|F_{i_s}| / |I|)` steps.
- `LZSERandomAccess` & `lzse_random_access` (**Theorem `thm:LZSE_random_access`**): combines the
  global factor IBST `B_F` (with precomputed exit-interval hints) and per-heavy-path IBSTs `B_P`
  into an `O(z_se)`-space (`≤ 3 * z_se` IBST nodes), `O(z_se)`-construction-time (`≤ 84 * z_se + 6`
  ops) structure supporting `O(log n)`-time random access (`≤ 21 * Nat.log 2 n + 6` steps) via
  Algorithm 1 (including the char-factor exit guard after heavy-path skip, witnessed by
  `algo1_char_exit_witness`).
-/

namespace Papers.arxiv_2506_20107

public section

/-! ### Logarithm telescoping inequality -/

private theorem nat_log2_div_add_le {a b c : ℕ} (hc : 0 < c) (hcb : c ≤ b) (hba : b ≤ a) :
    Nat.log 2 (a / b) + Nat.log 2 (b / c) ≤ Nat.log 2 (a / c) := by
  have hb : 0 < b := lt_of_lt_of_le hc hcb
  have hab1 : 1 ≤ a / b := (Nat.le_div_iff_mul_le hb).mpr (by simpa using hba)
  have hbc1 : 1 ≤ b / c := (Nat.le_div_iff_mul_le hc).mpr (by simpa using hcb)
  have h1 : 2 ^ Nat.log 2 (a / b) ≤ a / b := Nat.pow_log_le_self 2 (by omega)
  have h2 : 2 ^ Nat.log 2 (b / c) ≤ b / c := Nat.pow_log_le_self 2 (by omega)
  have hmul : (a / b) * (b / c) ≤ a / c := by
    rw [Nat.le_div_iff_mul_le hc]
    calc (a / b) * (b / c) * c = (a / b) * ((b / c) * c) := mul_assoc _ _ _
      _ ≤ (a / b) * b := Nat.mul_le_mul_left _ (Nat.div_mul_le_self b c)
      _ ≤ a := Nat.div_mul_le_self a b
  have hpow : 2 ^ (Nat.log 2 (a / b) + Nat.log 2 (b / c)) ≤ a / c := by
    rw [pow_add]
    exact le_trans (Nat.mul_le_mul h1 h2) hmul
  have hac1 : 1 ≤ a / c := (Nat.le_div_iff_mul_le hc).mpr (by simpa using le_trans hcb hba)
  exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hpow

/-! ### Part 1: Heavy-path exit intervals and `lem:heavy_skip` (`main.tex:537-611`) -/

/-- Classification of the exit interval returned by a heavy-path skip (`main.tex:598-605`). -/
inductive ExitKind where
  | left (j : ℕ)
  | bottom
  | right (j : ℕ)
  deriving DecidableEq

/-- Left exit interval length `|I_j^L| = posL(F_{i_{j+1}}) - srcL(F_{i_j})` (`main.tex:542`). -/
def pathLeftExitLen {α : Type*} (F : LZSEFactorization α) (P : List (Fin F.size)) (j : ℕ) : ℕ :=
  match P[j]?, P[j + 1]? with
  | some u, some v => F.posL v.1 - F.srcL u.1
  | _, _ => 0

/-- Right exit interval length `|I_j^R| = srcR(F_{i_j}) - posR(F_{i_{j+1}})`
(`main.tex:543-547`). -/
def pathRightExitLen {α : Type*} (F : LZSEFactorization α) (P : List (Fin F.size)) (j : ℕ) : ℕ :=
  match P[j]?, P[j + 1]? with
  | some u, some v => F.srcR u.1 - F.posR v.1
  | _, _ => 0

/-- Cumulative left boundary `L_j` along heavy path `P` (0-based, `main.tex:584-587`). -/
def pathL {α : Type*} (F : LZSEFactorization α) (P : List (Fin F.size)) : ℕ → ℕ
  | 0 => 0
  | j + 1 => pathL F P j + pathLeftExitLen F P j

/-- Cumulative right boundary `R_j = L_j + |F_{i_j}|` along heavy path `P` (`main.tex:588-593`). -/
def pathR {α : Type*} (F : LZSEFactorization α) (P : List (Fin F.size)) (j : ℕ) : ℕ :=
  match P[j]? with
  | some u => pathL F P j + F.factorLen u.1
  | none => pathL F P j

private theorem pathL_mono {α : Type*} (F : LZSEFactorization α) (P : List (Fin F.size)) :
    Monotone (pathL F P) := by
  intro a b hab
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact le_rfl
    · exact le_trans (ih (by omega)) (Nat.le_add_right _ _)

private theorem path_edge_split {α : Type*} (F : LZSEFactorization α) {u v : Fin F.size}
    (he : F.derivationEdge u v) :
    F.srcL u.1 ≤ F.posL v.1 ∧ F.posR v.1 ≤ F.srcR u.1 ∧
    (F.posL v.1 - F.srcL u.1) + F.factorLen v.1 + (F.srcR u.1 - F.posR v.1) =
      F.factorLen u.1 := by
  have hint := (F.derivationEdge_iff_interval u v).mp he
  rcases he with ⟨l, r, hc, _, _⟩
  have hsrc := F.srcR_sub_srcL u.2 hc
  have hpos := F.posR_eq_posL_add v.1
  omega

private theorem pathR_step {α : Type*} (F : LZSEFactorization α) (P : List (Fin F.size))
    (hP : ∀ j (hj : j + 1 < P.length), F.derivationEdge P[j] P[j + 1])
    {j : ℕ} (hj : j + 1 < P.length) :
    pathR F P j = pathR F P (j + 1) + pathRightExitLen F P j := by
  have hge1 : P[j]? = some (P[j]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hge2 : P[j + 1]? = some (P[j + 1]'hj) := List.getElem?_eq_getElem hj
  have hsp := path_edge_split F (hP j hj)
  simp only [pathR, pathL, pathLeftExitLen, pathRightExitLen, hge1, hge2]
  omega

private theorem pathR_antitone {α : Type*} (F : LZSEFactorization α) (P : List (Fin F.size))
    (hP : ∀ j (hj : j + 1 < P.length), F.derivationEdge P[j] P[j + 1])
    {a b : ℕ} (hab : a ≤ b) (hb : b < P.length) : pathR F P b ≤ pathR F P a := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; exact le_rfl
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact le_rfl
    · have h1 := pathR_step F P hP hb
      have h2 := ih (by omega) (by omega)
      omega

/-- Raw non-decreasing boundary sequence `L_0, ..., L_{ℓ-1}, R_{ℓ-1}, ..., R_0` (`main.tex:593`). -/
def pathRawB {α : Type*} (F : LZSEFactorization α) (P : List (Fin F.size)) (t : ℕ) : ℕ :=
  if t < P.length then pathL F P t else pathR F P (2 * P.length - 1 - t)

private theorem pathRawB_mono {α : Type*} (F : LZSEFactorization α) (P : List (Fin F.size))
    (hP : ∀ j (hj : j + 1 < P.length), F.derivationEdge P[j] P[j + 1])
    {t : ℕ} (ht : t + 1 < 2 * P.length) : pathRawB F P t ≤ pathRawB F P (t + 1) := by
  simp only [pathRawB]
  split_ifs with h1 h2 h3
  · exact pathL_mono F P (Nat.le_succ t)
  · have ht_eq : t = P.length - 1 := by omega
    have hidx : 2 * P.length - 1 - (t + 1) = P.length - 1 := by omega
    rw [hidx, ht_eq]
    have hget : P[P.length - 1]? = some (P[P.length - 1]'(by omega)) :=
      List.getElem?_eq_getElem (by omega)
    simp only [pathR, hget]
    exact Nat.le_add_right _ _
  · omega
  · exact pathR_antitone F P hP (by omega) (by omega)

/-- Linear-time compression of a non-decreasing boundary sequence `rawB 0 ≤ ... ≤ rawB n`
to a strictly increasing sequence `a 0 < ... < a cnt` (removing empty intervals, `main.tex:606`). -/
private structure CompressedBounds where
  cnt : ℕ
  a : ℕ → ℕ
  orig : ℕ → ℕ
  rank : ℕ → ℕ
  ops : ℕ

private def compressRawB (rawB : ℕ → ℕ) : ℕ → CompressedBounds
  | 0 => ⟨0, fun _ ↦ rawB 0, fun _ ↦ 0, fun _ ↦ 0, 1⟩
  | n + 1 =>
    let st := compressRawB rawB n
    if rawB n < rawB (n + 1) then
      { cnt := st.cnt + 1
        a := Function.update st.a (st.cnt + 1) (rawB (n + 1))
        orig := Function.update st.orig st.cnt n
        rank := Function.update st.rank (n + 1) (st.cnt + 1)
        ops := st.ops + 1 }
    else
      { st with
        rank := Function.update st.rank (n + 1) st.cnt
        ops := st.ops + 1 }

private theorem compressRawB_spec (rawB : ℕ → ℕ) :
    ∀ n, (∀ t < n, rawB t ≤ rawB (t + 1)) →
      let st := compressRawB rawB n
      st.cnt ≤ n ∧
      (∀ x < st.cnt, st.a x < st.a (x + 1)) ∧
      (∀ x < st.cnt, st.orig x < n ∧ st.a x = rawB (st.orig x) ∧
        st.a (x + 1) = rawB (st.orig x + 1)) ∧
      (∀ t ≤ n, st.rank t ≤ st.cnt ∧ st.a (st.rank t) = rawB t) ∧
      st.a st.cnt = rawB n ∧
      st.ops = n + 1 := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨le_rfl, fun x hx ↦ by simp [compressRawB] at hx,
      fun x hx ↦ by simp [compressRawB] at hx, ?_, rfl, rfl⟩
    intro t ht
    have : t = 0 := by omega
    subst this; exact ⟨le_rfl, rfl⟩
  | succ n ih =>
    intro hmono
    have hprev := ih (fun t ht ↦ hmono t (by omega))
    have hstep : rawB n ≤ rawB (n + 1) := hmono n (Nat.lt_succ_self n)
    simp only [compressRawB]
    generalize compressRawB rawB n = st at hprev ⊢
    split_ifs with hlt
    · dsimp only
      refine ⟨by have := hprev.1; omega, ?_, ?_, ?_, ?_, by have := hprev.2.2.2.2.2; omega⟩
      · intro x hx
        by_cases hxc : x = st.cnt
        · subst hxc
          rw [Function.update_self, Function.update_of_ne (by omega), hprev.2.2.2.2.1]
          exact hlt
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
          exact hprev.2.1 x (by omega)
      · intro x hx
        by_cases hxc : x = st.cnt
        · subst hxc
          rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega),
            hprev.2.2.2.2.1]
          exact ⟨Nat.lt_succ_self n, rfl, rfl⟩
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
          have ho := hprev.2.2.1 x (by omega)
          exact ⟨by omega, ho.2.1, ho.2.2⟩
      · intro t ht
        by_cases htn : t = n + 1
        · subst htn
          rw [Function.update_self, Function.update_self]
          exact ⟨le_rfl, rfl⟩
        · rw [Function.update_of_ne htn]
          have hr := hprev.2.2.2.1 t (by omega)
          rw [Function.update_of_ne (by omega)]
          exact ⟨by omega, hr.2⟩
      · rw [Function.update_self]
    · dsimp only
      have heq : rawB n = rawB (n + 1) := by omega
      refine ⟨by have := hprev.1; omega, hprev.2.1, ?_, ?_, ?_,
        by have := hprev.2.2.2.2.2; omega⟩
      · intro x hx
        have ho := hprev.2.2.1 x hx
        exact ⟨by omega, ho.2.1, ho.2.2⟩
      · intro t ht
        by_cases htn : t = n + 1
        · subst htn
          rw [Function.update_self]
          exact ⟨le_rfl, hprev.2.2.2.2.1.trans heq⟩
        · rw [Function.update_of_ne htn]
          exact hprev.2.2.2.1 t (by omega)
      · exact hprev.2.2.2.2.1.trans heq

/-- Linear-time precomputation of `pathL` array along `P` in `P.length` ops. -/
private def buildPathLArr {α : Type*} (F : LZSEFactorization α) (P : List (Fin F.size)) :
    ℕ → (ℕ → ℕ) × ℕ
  | 0 => (fun _ ↦ 0, 0)
  | j + 1 =>
    let (arr, ops) := buildPathLArr F P j
    (Function.update arr (j + 1) (arr j + pathLeftExitLen F P j), ops + 1)

private theorem buildPathLArr_spec {α : Type*} (F : LZSEFactorization α) (P : List (Fin F.size)) :
    ∀ k, (∀ j ≤ k, (buildPathLArr F P k).1 j = pathL F P j) ∧ (buildPathLArr F P k).2 = k := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun j hj ↦ ?_, rfl⟩
    have : j = 0 := by omega
    subst this; rfl
  | succ k ih =>
    refine ⟨fun j hj ↦ ?_, by simp [buildPathLArr, ih.2]⟩
    simp only [buildPathLArr]
    by_cases hjk : j = k + 1
    · subst hjk
      rw [Function.update_self, ih.1 k le_rfl]; rfl
    · rw [Function.update_of_ne hjk]
      exact ih.1 j (by omega)

/-- Heavy-path skip data structure of size `O(ℓ)` (`lem:heavy_skip`, `main.tex:575-611`). -/
structure HeavyPathIndex (z : ℕ) where
  /-- Sequence of factor indices along the heavy path `P`. -/
  path : List (Fin z)
  /-- Number of nonempty exit intervals after deduplicating raw boundaries (`≤ 2 * ℓ - 1`). -/
  cnt : ℕ
  /-- IBST index over the `cnt` nonempty exit intervals of `P`. -/
  ibst : IBSTIndex cnt
  /-- Maps each compressed interval index `x < cnt` back to its raw slot index `t < 2 * ℓ - 1`. -/
  orig : ℕ → ℕ
  /-- Precomputed IBST hint for each starting node `j < ℓ` along `P`. -/
  hints : ℕ → Option (IBSTHint cnt)
  /-- Precomputed cumulative left-offset array `L_j` (`j < ℓ`). -/
  pathLArr : ℕ → ℕ
  /-- Total preprocessing operations for this heavy path. -/
  buildOps : ℕ

private def buildPathHints {cnt : ℕ} (ibst : IBSTIndex cnt) (rank : ℕ → ℕ) (len : ℕ) :
    ℕ → (ℕ → Option (IBSTHint cnt)) × ℕ
  | 0 => (fun _ ↦ none, 0)
  | k + 1 =>
    let (hs, ops) := buildPathHints ibst rank len k
    let lo := rank k
    let hi := rank (2 * len - 1 - k)
    let hOpt :=
      if h : lo < hi ∧ hi ≤ cnt then some (ibst.computeHint h.1 h.2) else none
    (Function.update hs k hOpt, ops + 3)

private theorem buildPathHints_spec {cnt : ℕ} (ibst : IBSTIndex cnt) (rank : ℕ → ℕ) (len : ℕ) :
    ∀ k, (∀ j < k, (buildPathHints ibst rank len k).1 j =
        if h : rank j < rank (2 * len - 1 - j) ∧ rank (2 * len - 1 - j) ≤ cnt then
          some (ibst.computeHint h.1 h.2)
        else none) ∧
      (buildPathHints ibst rank len k).2 = 3 * k := by
  intro k
  induction k with
  | zero => exact ⟨fun j hj ↦ by omega, rfl⟩
  | succ k ih =>
    refine ⟨fun j hj ↦ ?_, by simp [buildPathHints, ih.2]; omega⟩
    simp only [buildPathHints]
    by_cases hjk : j = k
    · subst hjk; rw [Function.update_self]
    · rw [Function.update_of_ne hjk]; exact ih.1 j (by omega)

namespace HeavyPathIndex

/-- Build the `O(ℓ)`-space, `O(ℓ)`-time skip structure for heavy path `P` (`lem:heavy_skip`). -/
def build {α : Type*} (F : LZSEFactorization α) (P : List (Fin F.size)) :
    HeavyPathIndex F.size :=
  let (lArr, lOps) := buildPathLArr F P P.length
  let rawB : ℕ → ℕ := fun t ↦
    if t < P.length then lArr t
    else
      let j := 2 * P.length - 1 - t
      match P[j]? with
      | some u => lArr j + F.factorLen u.1
      | none => lArr j
  let comp := compressRawB rawB (2 * P.length - 1)
  let ibst := IBSTIndex.build comp.cnt comp.a
  let (hs, hOps) := buildPathHints ibst comp.rank P.length P.length
  { path := P
    cnt := comp.cnt
    ibst := ibst
    orig := comp.orig
    hints := hs
    pathLArr := lArr
    buildOps := lOps + comp.ops + ibst.buildOps + hOps }

/-- Compute the exit position `(j_e, r_e)` and exit interval kind from `(j_s, r_s)` on `P` in
`O(log (|F_{i_s}| / |I|))` steps (`lem:heavy_skip`). Returns `((j_e, r_e, kind), steps)`. -/
def skip {z : ℕ} (hp : HeavyPathIndex z) (js rs : ℕ) : (ℕ × ℕ × ExitKind) × ℕ :=
  let q := hp.pathLArr js + rs
  match hp.hints js with
  | none => ((js, rs, .bottom), 1)
  | some hint =>
    let (res, steps) := hp.ibst.searchWithHint hint q
    match res with
    | none => ((js, rs, .bottom), steps)
    | some x =>
      let t := hp.orig x.1
      if t < hp.path.length - 1 then
        ((t, q - hp.pathLArr t, .left t), steps)
      else if t = hp.path.length - 1 then
        let je := hp.path.length - 1
        ((je, q - hp.pathLArr je, .bottom), steps)
      else
        let je := 2 * hp.path.length - 2 - t
        ((je, q - hp.pathLArr je, .right je), steps)

private theorem restore_along_path {α : Type*} (F : LZSEFactorization α) (P : List (Fin F.size))
    (hP : ∀ j (hj : j + 1 < P.length), F.derivationEdge P[j] P[j + 1])
    {q : ℕ} :
    ∀ d js je (hje : je < P.length), je - js = d → (hle : js ≤ je) →
      pathL F P je ≤ q → q < pathR F P je →
      ∃ (hrs : q - pathL F P js < F.factorLen (P[js]'(by omega)).1)
        (hre : q - pathL F P je < F.factorLen (P[je]'hje).1),
        F.restore (P[js]'(by omega)).1 (P[js]'(by omega)).2 (q - pathL F P js) hrs =
        F.restore (P[je]'hje).1 (P[je]'hje).2 (q - pathL F P je) hre := by
  intro d
  induction d with
  | zero =>
    intro js je hje hdiff hle hqL hqR
    have heq : js = je := by omega
    subst heq
    have hget : P[js]? = some (P[js]'hje) := List.getElem?_eq_getElem hje
    simp only [pathR, hget] at hqR
    exact ⟨by omega, by omega, rfl⟩
  | succ d ih =>
    intro js je hje hdiff hle hqL hqR
    have hrec := ih (js + 1) je hje (by omega) (by omega) hqL hqR
    rcases hrec with ⟨hrs1, hre, hrest_eq⟩
    have hjs1 : js + 1 < P.length := by omega
    have hjs : js < P.length := by omega
    have hge1 : P[js]? = some (P[js]'hjs) := List.getElem?_eq_getElem hjs
    have hge2 : P[js + 1]? = some (P[js + 1]'hjs1) := List.getElem?_eq_getElem hjs1
    have hqL_js : pathL F P js ≤ q := le_trans (pathL_mono F P hle) hqL
    have hqR_js : q < pathR F P js := lt_of_lt_of_le hqR (pathR_antitone F P hP hle hje)
    have hrs : q - pathL F P js < F.factorLen (P[js]'hjs).1 := by
      simp only [pathR, hge1] at hqR_js; omega
    refine ⟨hrs, hre, ?_⟩
    rw [← hrest_eq]
    have hedge := hP js hjs1
    rcases hedge with ⟨l, r, hc, hlj, hjr⟩
    have hsp := path_edge_split F (hP js hjs1)
    have hqL_js1 : pathL F P (js + 1) ≤ q := le_trans (pathL_mono F P (by omega)) hqL
    have hsrc_le : F.srcL (P[js]'hjs).1 ≤ F.posL (P[js + 1]'hjs1).1 := by
      rw [F.srcL_copy (P[js]'hjs).2 hc]; exact F.posL_mono hlj
    have hpos_eq : F.srcL (P[js]'hjs).1 + (q - pathL F P js) =
        F.posL (P[js + 1]'hjs1).1 + (q - pathL F P (js + 1)) := by
      simp only [pathL, pathLeftExitLen, hge1, hge2] at hqL_js1 ⊢
      omega
    -- Unfold one step of `F.restore` via `restore_eq_getElem`!
    rw [F.restore_eq_getElem (P[js]'hjs).2 hrs, F.restore_eq_getElem (P[js + 1]'hjs1).2 hrs1]
    have h1 := (F.getElem_expand_of_pos (P[js]'hjs).2 hrs).2
    have h2 := (F.getElem_expand_of_pos (P[js + 1]'hjs1).2 hrs1).2
    rw [h1, h2]
    have hcr : (F.factorStr (P[js]'hjs).1)[q - pathL F P js]'hrs =
        (F.concatRange l r)[q - pathL F P js]'(by
          rw [← F.factorStr_copy (P[js]'hjs).2 hc]; exact hrs) := by
      simp only [F.factorStr_copy (P[js]'hjs).2 hc]
    rw [hcr]
    have hlr : l ≤ r ∧ r < (P[js]'hjs).1 := by
      have := F.valid (P[js]'hjs).1 (P[js]'hjs).2; rwa [hc] at this
    have hce := (F.getElem_concatRange hlr.1 (lt_trans hlr.2 (P[js]'hjs).2)
      (by rw [← F.factorStr_copy (P[js]'hjs).2 hc]; exact hrs)).2
    rw [hce, ← h2]
    congr 1
    rw [← F.srcL_copy (P[js]'hjs).2 hc]
    exact hpos_eq

/-- **Lemma `lem:heavy_skip` (`main.tex:575-611`)**:
`HeavyPathIndex.build F P` uses `≤ 2 * P.length` IBST nodes and `≤ 40 * P.length + 5` build ops,
and `skip js rs` returns the exact exit position `(j_e, r_e)` and exit interval kind `kind` in
`≤ 4 + Nat.log 2 (F.factorLen P[js] / exitLen)` steps. -/
theorem build_and_skip_spec {α : Type*} (F : LZSEFactorization α) (P : List (Fin F.size))
    (hP_ne : P ≠ [])
    (hP_edge : ∀ j (hj : j + 1 < P.length), F.derivationEdge P[j] P[j + 1]) :
    let hp := build F P
    hp.cnt ≤ 2 * P.length ∧
    hp.buildOps ≤ 40 * P.length + 5 ∧
    ∀ (js : ℕ) (hjs : js < P.length) (rs : ℕ) (hrs : rs < F.factorLen (P[js]'hjs).1),
      let res := hp.skip js rs
      let je := res.1.1
      let re := res.1.2.1
      let kind := res.1.2.2
      ∃ (hje : je < P.length) (hre : re < F.factorLen (P[je]'hje).1) (exitLen : ℕ),
        js ≤ je ∧ 0 < exitLen ∧ exitLen ≤ F.factorLen (P[js]'hjs).1 ∧
        F.restore (P[js]'hjs).1 (P[js]'hjs).2 rs hrs =
          F.restore (P[je]'hje).1 (P[je]'hje).2 re hre ∧
        (match kind with
         | .left j => j = je ∧ ∃ (hj1 : je + 1 < P.length),
             exitLen = pathLeftExitLen F P je ∧
             F.srcL (P[je]'hje).1 + re < F.posL (P[je + 1]'hj1).1
         | .right j => j = je ∧ ∃ (hj1 : je + 1 < P.length),
             exitLen = pathRightExitLen F P je ∧
             F.posR (P[je + 1]'hj1).1 ≤ F.srcL (P[je]'hje).1 + re
         | .bottom => je = P.length - 1 ∧ exitLen = F.factorLen (P[je]'hje).1) ∧
        res.2 ≤ 4 + Nat.log 2 (F.factorLen (P[js]'hjs).1 / exitLen) := by
  have hlen_pos : 0 < P.length := List.length_pos_of_ne_nil hP_ne
  set lRes := buildPathLArr F P P.length
  have hlSpec := buildPathLArr_spec F P P.length
  let rawB : ℕ → ℕ := fun t ↦
    if t < P.length then lRes.1 t
    else
      let j := 2 * P.length - 1 - t
      match P[j]? with
      | some u => lRes.1 j + F.factorLen u.1
      | none => lRes.1 j
  have hrawB_eq : ∀ t ≤ 2 * P.length - 1, rawB t = pathRawB F P t := by
    intro t ht
    simp only [rawB, pathRawB]
    split_ifs with hlt
    · exact hlSpec.1 t (le_of_lt hlt)
    · have hj : 2 * P.length - 1 - t ≤ P.length := by omega
      simp only [pathR]
      cases P[2 * P.length - 1 - t]? with
      | none => exact hlSpec.1 (2 * P.length - 1 - t) hj
      | some u => dsimp only [lRes]; rw [hlSpec.1 (2 * P.length - 1 - t) hj]
  have hrawB_mono : ∀ t < 2 * P.length - 1, rawB t ≤ rawB (t + 1) := by
    intro t ht
    rw [hrawB_eq t (by omega), hrawB_eq (t + 1) (by omega)]
    exact pathRawB_mono F P hP_edge (by omega)
  set comp := compressRawB rawB (2 * P.length - 1)
  have hcomp := compressRawB_spec rawB (2 * P.length - 1) hrawB_mono
  have hcomp_mono : ∀ x < comp.cnt, comp.a x < comp.a (x + 1) := hcomp.2.1
  set ibst := IBSTIndex.build comp.cnt comp.a
  have hibst_ops : ibst.buildOps ≤ 16 * comp.cnt + 3 := IBSTIndex.build_ops_le hcomp_mono
  have hhints := buildPathHints_spec ibst comp.rank P.length P.length
  have hcomp_cnt : comp.cnt ≤ 2 * P.length - 1 := hcomp.1
  have hcomp_ops : comp.ops = 2 * P.length - 1 + 1 := hcomp.2.2.2.2.2
  have hl_ops : lRes.2 = P.length := hlSpec.2
  have hh_ops : (buildPathHints ibst comp.rank P.length P.length).2 = 3 * P.length := hhints.2
  refine ⟨by change comp.cnt ≤ 2 * P.length; omega, ?_, ?_⟩
  · change lRes.2 + comp.ops + ibst.buildOps + (buildPathHints ibst comp.rank P.length P.length).2 ≤
      40 * P.length + 5
    omega
  · intro js hjs rs hrs
    set hp := build F P
    have hpathL_js : hp.pathLArr js = pathL F P js := hlSpec.1 js (le_of_lt hjs)
    have hlo_rank : comp.rank js ≤ comp.cnt ∧ comp.a (comp.rank js) = rawB js :=
      hcomp.2.2.2.1 js (by omega)
    have hhi_rank : comp.rank (2 * P.length - 1 - js) ≤ comp.cnt ∧
        comp.a (comp.rank (2 * P.length - 1 - js)) = rawB (2 * P.length - 1 - js) :=
      hcomp.2.2.2.1 (2 * P.length - 1 - js) (by omega)
    have hlo_val : comp.a (comp.rank js) = pathL F P js := by
      rw [hlo_rank.2, hrawB_eq js (by omega)]
      simp [pathRawB, hjs]
    have hhi_val : comp.a (comp.rank (2 * P.length - 1 - js)) = pathR F P js := by
      rw [hhi_rank.2, hrawB_eq (2 * P.length - 1 - js) (by omega)]
      have hge : ¬ (2 * P.length - 1 - js < P.length) := by omega
      simp only [pathRawB, hge, ↓reduceIte]
      have hidx : 2 * P.length - 1 - (2 * P.length - 1 - js) = js := by omega
      rw [hidx]
    have hjs_get : P[js]? = some (P[js]'hjs) := List.getElem?_eq_getElem hjs
    have hpathR_js : pathR F P js = pathL F P js + F.factorLen (P[js]'hjs).1 := by
      simp [pathR, hjs_get]
    have hrank_lt : comp.rank js < comp.rank (2 * P.length - 1 - js) := by
      by_contra hge
      have hmono_a : comp.a (comp.rank (2 * P.length - 1 - js)) ≤ comp.a (comp.rank js) :=
        mono_of_step hcomp_mono (show comp.rank (2 * P.length - 1 - js) ≤ comp.rank js by omega)
          hlo_rank.1
      have hpos := F.factorLen_pos (P[js]'hjs).2
      omega
    have hhint_eq : hp.hints js = some (ibst.computeHint hrank_lt hhi_rank.1) := by
      change (buildPathHints ibst comp.rank P.length P.length).1 js = _
      rw [hhints.1 js hjs]
      have hc : comp.rank js < comp.rank (2 * P.length - 1 - js) ∧
          comp.rank (2 * P.length - 1 - js) ≤ comp.cnt := ⟨hrank_lt, hhi_rank.1⟩
      split_ifs
      rfl
    set q := hp.pathLArr js + rs
    have hq_lo : comp.a (comp.rank js) ≤ q := by rw [hlo_val]; omega
    have hq_hi : q < comp.a (comp.rank (2 * P.length - 1 - js)) := by
      rw [hhi_val, hpathR_js]; omega
    rcases IBSTIndex.searchWithHint_spec hcomp_mono hrank_lt hhi_rank.1 hq_lo hq_hi with
      ⟨x, hx_res, hx_lo, hx_hi, hx_ql, hx_qr, hx_steps⟩
    have horig : comp.orig x.1 < 2 * P.length - 1 ∧
        comp.a x.1 = rawB (comp.orig x.1) ∧ comp.a (x.1 + 1) = rawB (comp.orig x.1 + 1) :=
      hcomp.2.2.1 x.1 x.2
    set t := comp.orig x.1
    have ht_lt : t < 2 * P.length - 1 := horig.1
    have hax_eq : comp.a x.1 = pathRawB F P t := by
      rw [horig.2.1, hrawB_eq t (by omega)]
    have hax1_eq : comp.a (x.1 + 1) = pathRawB F P (t + 1) := by
      rw [horig.2.2, hrawB_eq (t + 1) (by omega)]
    have hspan_eq : comp.a (comp.rank (2 * P.length - 1 - js)) - comp.a (comp.rank js) =
        F.factorLen (P[js]'hjs).1 := by
      rw [hhi_val, hlo_val, hpathR_js]; omega
    -- Now case split on `t` relative to `P.length - 1`
    have hx_res' :
        (hp.ibst.searchWithHint (ibst.computeHint hrank_lt hhi_rank.1) (hp.pathLArr js + rs)).1 =
          some x := hx_res
    have hskip_val : hp.skip js rs =
        if t < P.length - 1 then
          ((t, q - hp.pathLArr t, ExitKind.left t),
            (ibst.searchWithHint (ibst.computeHint hrank_lt hhi_rank.1) q).2)
        else if t = P.length - 1 then
          ((P.length - 1, q - hp.pathLArr (P.length - 1), ExitKind.bottom),
            (ibst.searchWithHint (ibst.computeHint hrank_lt hhi_rank.1) q).2)
        else
          ((2 * P.length - 2 - t, q - hp.pathLArr (2 * P.length - 2 - t),
              ExitKind.right (2 * P.length - 2 - t)),
            (ibst.searchWithHint (ibst.computeHint hrank_lt hhi_rank.1) q).2) := by
      simp only [skip, hhint_eq]
      rw [hx_res']
      rfl
    dsimp only
    rw [hskip_val]
    split_ifs with htL htB
    all_goals dsimp only
    · -- Left exit: `t < P.length - 1`, `je = t`
      have ht_pathL : pathRawB F P t = pathL F P t := by simp [pathRawB, show t < P.length by omega]
      have ht1_pathL : pathRawB F P (t + 1) = pathL F P (t + 1) := by
        simp [pathRawB, show t + 1 < P.length by omega]
      have hqt_lo : pathL F P t ≤ q := by rw [← ht_pathL, ← hax_eq]; exact hx_ql
      have hqt_hi : q < pathL F P (t + 1) := by rw [← ht1_pathL, ← hax1_eq]; exact hx_qr
      have hjs_le_t : js ≤ t := by
        by_contra hgt
        have := pathL_mono F P (show t + 1 ≤ js by omega)
        omega
      have ht_get : P[t]? = some (P[t]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have ht1_get : P[t + 1]? = some (P[t + 1]'(by omega)) := List.getElem?_eq_getElem (by omega)
      have hsp := path_edge_split F (hP_edge t (by omega))
      have hqt_R : q < pathR F P t := by
        simp only [pathR, ht_get]
        simp only [pathL, pathLeftExitLen, ht_get, ht1_get] at hqt_hi
        omega
      have hpathL_t : hp.pathLArr t = pathL F P t := hlSpec.1 t (by omega)
      have hrest := restore_along_path F P hP_edge (t - js) js t (by omega) rfl hjs_le_t hqt_lo
        hqt_R
      rcases hrest with ⟨hrs', hre, hrest_eq⟩
      have hrs_eq : q - pathL F P js = rs := by omega
      have hlen_exit : comp.a (x.1 + 1) - comp.a x.1 = pathLeftExitLen F P t := by
        rw [hax1_eq, hax_eq, ht1_pathL, ht_pathL]; simp [pathL]
      refine ⟨by omega, by rw [hpathL_t]; exact hre, pathLeftExitLen F P t, hjs_le_t, ?_, ?_, ?_,
        ?_, ?_⟩
      · simp only [pathL] at hqt_hi; omega
      · have h1 := hcomp_mono x.1 x.2
        have h2 := mono_of_step hcomp_mono hx_lo (by omega)
        have h3 := mono_of_step hcomp_mono
          (show x.1 + 1 ≤ comp.rank (2 * P.length - 1 - js) by omega) hhi_rank.1
        omega
      · simp only [hpathL_t]
        convert hrest_eq using 2; omega
      · refine ⟨rfl, by omega, rfl, ?_⟩
        rw [hpathL_t]
        simp only [pathL, pathLeftExitLen, ht_get, ht1_get] at hqt_hi
        omega
      · rw [hspan_eq, hlen_exit] at hx_steps; exact hx_steps
    · -- Bottom exit: `t = P.length - 1`, `je = P.length - 1`
      set je := P.length - 1
      have hje_lt : je < P.length := by omega
      have ht_pathL : pathRawB F P t = pathL F P je := by
        simp [pathRawB, htB, show je < P.length by omega]
      have ht1_pathR : pathRawB F P (t + 1) = pathR F P je := by
        have hge : ¬ (t + 1 < P.length) := by omega
        have hidx : 2 * P.length - 1 - (t + 1) = je := by omega
        simp [pathRawB, hge, hidx]
      have hq_jeL : pathL F P je ≤ q := by rw [← ht_pathL, ← hax_eq]; exact hx_ql
      have hq_jeR : q < pathR F P je := by rw [← ht1_pathR, ← hax1_eq]; exact hx_qr
      have hpathL_je : hp.pathLArr je = pathL F P je := hlSpec.1 je (by omega)
      have hrest := restore_along_path F P hP_edge (je - js) js je hje_lt rfl (by omega) hq_jeL
        hq_jeR
      rcases hrest with ⟨hrs', hre, hrest_eq⟩
      have hje_get : P[je]? = some (P[je]'hje_lt) := List.getElem?_eq_getElem hje_lt
      have hlen_exit : comp.a (x.1 + 1) - comp.a x.1 = F.factorLen (P[je]'hje_lt).1 := by
        rw [hax1_eq, hax_eq, ht1_pathR, ht_pathL]
        simp [pathR, hje_get]
      refine ⟨hje_lt, by rw [hpathL_je]; exact hre, F.factorLen (P[je]'hje_lt).1, by omega,
        F.factorLen_pos (P[je]'hje_lt).2, ?_, ?_, ⟨rfl, rfl⟩, ?_⟩
      · have h2 := mono_of_step hcomp_mono hx_lo (by omega)
        have h3 := mono_of_step hcomp_mono
          (show x.1 + 1 ≤ comp.rank (2 * P.length - 1 - js) by omega) hhi_rank.1
        omega
      · have hpathL_je' : hp.pathLArr (P.length - 1) = pathL F P je := hpathL_je
        simp only [hpathL_je']
        convert hrest_eq using 2; omega
      · rw [hspan_eq, hlen_exit] at hx_steps; exact hx_steps
    · -- Right exit: `P.length ≤ t`, `je = 2 * P.length - 2 - t`
      set je := 2 * P.length - 2 - t
      have hje1 : je + 1 < P.length := by omega
      have hje_lt : je < P.length := by omega
      have ht_pathR : pathRawB F P t = pathR F P (je + 1) := by
        have hge : ¬ (t < P.length) := by omega
        have hidx : 2 * P.length - 1 - t = je + 1 := by omega
        simp [pathRawB, hge, hidx]
      have ht1_pathR : pathRawB F P (t + 1) = pathR F P je := by
        have hge : ¬ (t + 1 < P.length) := by omega
        have hidx : 2 * P.length - 1 - (t + 1) = je := by omega
        simp [pathRawB, hge, hidx]
      have hq_loR : pathR F P (je + 1) ≤ q := by rw [← ht_pathR, ← hax_eq]; exact hx_ql
      have hq_hiR : q < pathR F P je := by rw [← ht1_pathR, ← hax1_eq]; exact hx_qr
      have hjs_le_je : js ≤ je := by
        by_contra hgt
        have := pathR_antitone F P hP_edge (show je + 1 ≤ js by omega) hjs
        omega
      have hje_get : P[je]? = some (P[je]'hje_lt) := List.getElem?_eq_getElem hje_lt
      have hje1_get : P[je + 1]? = some (P[je + 1]'hje1) := List.getElem?_eq_getElem hje1
      have hsp := path_edge_split F (hP_edge je hje1)
      have hq_jeL : pathL F P je ≤ q := by
        have h1 : pathL F P je ≤ pathL F P (je + 1) := pathL_mono F P (Nat.le_succ je)
        have h2 : pathL F P (je + 1) ≤ pathR F P (je + 1) := by
          simp only [pathR, hje1_get]; exact Nat.le_add_right _ _
        omega
      have hpathL_je : hp.pathLArr je = pathL F P je := hlSpec.1 je (by omega)
      have hrest := restore_along_path F P hP_edge (je - js) js je hje_lt rfl hjs_le_je hq_jeL
        hq_hiR
      rcases hrest with ⟨hrs', hre, hrest_eq⟩
      have hstepR := pathR_step F P hP_edge hje1
      have hlen_exit : comp.a (x.1 + 1) - comp.a x.1 = pathRightExitLen F P je := by
        rw [hax1_eq, hax_eq, ht1_pathR, ht_pathR]; omega
      refine ⟨hje_lt, by rw [hpathL_je]; exact hre, pathRightExitLen F P je, hjs_le_je, ?_, ?_,
        ?_, ?_, ?_⟩
      · omega
      · have h2 := mono_of_step hcomp_mono hx_lo (by omega)
        have h3 := mono_of_step hcomp_mono
          (show x.1 + 1 ≤ comp.rank (2 * P.length - 1 - js) by omega) hhi_rank.1
        omega
      · simp only [hpathL_je]
        convert hrest_eq using 2; omega
      · refine ⟨rfl, hje1, rfl, ?_⟩
        rw [hpathL_je]
        simp only [pathR, pathL, pathLeftExitLen, hje_get, hje1_get] at hq_loR
        have hpr := F.posR_eq_posL_add (P[je + 1]'hje1).1
        omega
      · rw [hspan_eq, hlen_exit] at hx_steps; exact hx_steps

end HeavyPathIndex

/-! ### Part 2: Full Random Access Data Structure & Algorithm 1 (`thm:LZSE_random_access`) -/

/-- Precomputed `O(z_se)`-space data structure supporting `O(log n)`-time random access on an
LZSE factorization (`thm:LZSE_random_access`, `main.tex:454-457, 615-658`). -/
structure LZSERandomAccess (α : Type*) (z : ℕ) where
  /-- Underlying list of LZSE factors. -/
  factors : List (LZSEFactor α)
  /-- Precomputed starting positions `posL(i)` (`0 ≤ i ≤ z`). -/
  posL : ℕ → ℕ
  /-- Precomputed source starting positions `srcL(i)` (`0 ≤ i < z`). -/
  srcL : ℕ → ℕ
  /-- Global factor IBST `B_F` over `[posL(i), posL(i + 1))`. -/
  globalIBST : IBSTIndex z
  /-- Precomputed hint on `B_F` for the left exit interval of each copy factor. -/
  leftHint : Fin z → Option (IBSTHint z)
  /-- Precomputed hint on `B_F` for the right exit interval of each copy factor. -/
  rightHint : Fin z → Option (IBSTHint z)
  /-- Precomputed hint on `B_F` for the full source interval `[l, r + 1)` of each copy factor. -/
  fullHint : Fin z → Option (IBSTHint z)
  /-- Linear-time SymCPD decomposition of the derivation DAG. -/
  cpd : LZSEFactorization.LZSESymCPD z
  /-- Per-heavy-path skip indices `B_P` for all heavy paths in `cpd.paths`. -/
  pathIBSTs : List (HeavyPathIndex z)
  /-- Total preprocessing operations (`≤ 84 * z + 6`). -/
  buildOps : ℕ

private def buildPosLArr {α : Type*} (F : LZSEFactorization α) (s : Fin F.size → ℕ) :
    ∀ k : ℕ, k ≤ F.size → (ℕ → ℕ) × ℕ
  | 0, _ => (fun _ ↦ 0, 0)
  | k + 1, hk =>
    let (arr, ops) := buildPosLArr F s k (by omega)
    let hk' : k < F.size := Nat.lt_of_succ_le hk
    (Function.update arr (k + 1) (arr k + s ⟨k, hk'⟩), ops + 1)

private theorem buildPosLArr_spec {α : Type*} (F : LZSEFactorization α) (s : Fin F.size → ℕ)
    (hs : ∀ i : Fin F.size, s i = F.factorLen i.1) :
    ∀ k (hk : k ≤ F.size),
      (∀ t ≤ k, (buildPosLArr F s k hk).1 t = F.posL t) ∧
      (buildPosLArr F s k hk).2 = k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun t ht ↦ ?_, rfl⟩
    have : t = 0 := by omega
    subst this; simp [buildPosLArr]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    refine ⟨fun t ht ↦ ?_, by simp [buildPosLArr, hprev.2]⟩
    simp only [buildPosLArr]
    by_cases htk : t = k + 1
    · subst htk
      rw [Function.update_self, hprev.1 k le_rfl, hs ⟨k, Nat.lt_of_succ_le hk⟩,
        F.posL_succ, F.posR_eq_posL_add]
    · rw [Function.update_of_ne htk]
      exact hprev.1 t (by omega)

private def buildPathIBSTsAux {α : Type*} (F : LZSEFactorization α) :
    List (List (Fin F.size)) → List (HeavyPathIndex F.size) × ℕ
  | [] => ([], 0)
  | P :: rest =>
    let hp := HeavyPathIndex.build F P
    let (hps, ops) := buildPathIBSTsAux F rest
    (hp :: hps, hp.buildOps + ops)

private theorem buildPathIBSTsAux_spec {α : Type*} (F : LZSEFactorization α)
    (ps : List (List (Fin F.size)))
    (hps_ok : ∀ P ∈ ps, P ≠ [] ∧
      ∀ j (hj : j + 1 < P.length), F.derivationEdge P[j] P[j + 1]) :
    let res := buildPathIBSTsAux F ps
    res.1 = ps.map (HeavyPathIndex.build F) ∧
    (res.1.map fun hp ↦ hp.cnt).sum ≤ 2 * ps.flatten.length ∧
    res.2 ≤ 45 * ps.flatten.length := by
  induction ps with
  | nil => simp [buildPathIBSTsAux]
  | cons P rest ih =>
    have hP := hps_ok P List.mem_cons_self
    have hrec := ih fun Q hQ ↦ hps_ok Q (List.mem_cons_of_mem P hQ)
    have hbp := HeavyPathIndex.build_and_skip_spec F P hP.1 hP.2
    have hP_pos : 1 ≤ P.length := List.length_pos_of_ne_nil hP.1
    refine ⟨?_, ?_, ?_⟩
    · simp only [buildPathIBSTsAux, List.map_cons, hrec.1]
    · simp only [buildPathIBSTsAux, List.map_cons, List.sum_cons, List.flatten_cons,
        List.length_append]
      have h1 := hbp.1; have h2 := hrec.2.1; omega
    · simp only [buildPathIBSTsAux, List.flatten_cons, List.length_append]
      have h1 := hbp.2.1; have h2 := hrec.2.2; omega

namespace LZSERandomAccess

/-- Construct the `O(z_se)`-space, `O(z_se)`-time random-access structure
(`thm:LZSE_random_access`). -/
def build {α : Type*} (F : LZSEFactorization α) : LZSERandomAccess α F.size :=
  let cpd := F.computeSymCPD
  let (posArr, posOps) := buildPosLArr F cpd.ns F.size le_rfl
  let srcArr : ℕ → ℕ := fun i ↦
    match F.factors[i]? with
    | some (.copy l _) => posArr l
    | _ => 0
  let gIBST := IBSTIndex.build F.size posArr
  let lHint : Fin F.size → Option (IBSTHint F.size) := fun i ↦
    match F.factors[i.1], cpd.heavyChild i with
    | .copy l _, some hc =>
      if hok : l < hc.1 ∧ hc.1 ≤ F.size then some (gIBST.computeHint hok.1 hok.2) else none
    | _, _ => none
  let rHint : Fin F.size → Option (IBSTHint F.size) := fun i ↦
    match F.factors[i.1], cpd.heavyChild i with
    | .copy _ r, some hc =>
      if hok : hc.1 + 1 < r + 1 ∧ r + 1 ≤ F.size then
        some (gIBST.computeHint hok.1 hok.2)
      else none
    | _, _ => none
  let fHint : Fin F.size → Option (IBSTHint F.size) := fun i ↦
    match F.factors[i.1] with
    | .copy l r =>
      if hok : l < r + 1 ∧ r + 1 ≤ F.size then some (gIBST.computeHint hok.1 hok.2) else none
    | .char _ => none
  let (pIBSTs, pOps) := buildPathIBSTsAux F cpd.paths
  { factors := F.factors
    posL := posArr
    srcL := srcArr
    globalIBST := gIBST
    leftHint := lHint
    rightHint := rHint
    fullHint := fHint
    cpd := cpd
    pathIBSTs := pIBSTs
    buildOps := cpd.buildOps + posOps + F.size + gIBST.buildOps + 9 * F.size + pOps }

/-- Total number of IBST nodes across the global IBST and all heavy-path IBSTs (`O(z_se)` space). -/
def totalIBSTNodes {α : Type*} {z : ℕ} (ra : LZSERandomAccess α z) : ℕ :=
  z + (ra.pathIBSTs.map fun hp ↦ hp.cnt).sum

/-- Main loop of Algorithm 1 (`main.tex:628-634`) with the char-factor exit guard after heavy-path
skip. Returns `(result, steps)`. -/
def accessLoop {α : Type*} {z : ℕ} (ra : LZSERandomAccess α z) :
    Fin z → ℕ → ℕ → Option α × ℕ
  | _, _, 0 => (none, 0)
  | u, r, fuel + 1 =>
    match ra.factors[u.1]? with
    | some (.char c) => (some c, 0)
    | some (.copy _ _) =>
      match ra.pathIBSTs[ra.cpd.pathIdx u]? with
      | none => (none, 0)
      | some hp =>
        let ((je, re, kind), s1) := hp.skip (ra.cpd.posInPath u) r
        match hp.path[je]? with
        | none => (none, s1)
        | some u' =>
          match ra.factors[u'.1]? with
          | some (.char c) => (some c, s1)
          | some (.copy _ _) =>
            let hintOpt :=
              match kind with
              | .left _ => ra.leftHint u'
              | .right _ => ra.rightHint u'
              | .bottom => ra.fullHint u'
            match hintOpt with
            | none => (none, s1)
            | some hint =>
              let q := ra.srcL u'.1 + re
              let (vOpt, s2) := ra.globalIBST.searchWithHint hint q
              match vOpt with
              | none => (none, s1 + s2)
              | some v =>
                let rv := q - ra.posL v.1
                let (ans, sRest) := ra.accessLoop v rv fuel
                (ans, s1 + s2 + sRest)
          | none => (none, s1)
    | none => (none, 0)

/-- Algorithm 1 (`main.tex:622-636`): random access to position `p` returning `(char?, steps)`. -/
def access {α : Type*} {z : ℕ} (ra : LZSERandomAccess α z) (p : ℕ) : Option α × ℕ :=
  let (uOpt, s0) := ra.globalIBST.search p
  match uOpt with
  | none => (none, s0)
  | some u =>
    let (ans, sLoop) := ra.accessLoop u (p - ra.posL u.1) (z + 1)
    (ans, s0 + sLoop)

private theorem heavy_prefix_path {V : ℕ} (D : FinDAG V) (P : List (Fin V))
    (hP_heavy : ∀ idx (h : idx + 1 < P.length), D.isHeavy P[idx] P[idx + 1])
    {js je : ℕ} (hjs_le : js ≤ je) (hje : je < P.length) :
    ∀ {tail : List (Fin V)}, (tail = [] ∨ ∃ v, tail.head? = some v ∧ v ∈ D.adj (P[je]'hje)) →
      D.IsPath (P[je]'hje :: tail) →
      ∃ π : List (Fin V), π.head? = some (P[js]'(by omega)) ∧ D.IsPath π ∧
        D.lightCount π = D.lightCount (P[je]'hje :: tail) := by
  intro tail _ htail_path
  induction hdiff : je - js generalizing js with
  | zero =>
    have heq : js = je := by omega
    subst heq
    exact ⟨P[js]'hje :: tail, rfl, htail_path, rfl⟩
  | succ d ih =>
    have hrec := ih (js := js + 1) (by omega) (by omega)
    rcases hrec with ⟨π, hhead, hpath, hlc⟩
    have hjs1 : js + 1 < P.length := by omega
    have hh : D.isHeavy (P[js]'(by omega)) (P[js + 1]'hjs1) := hP_heavy js hjs1
    cases hπ : π with
    | nil => rw [hπ] at hhead; simp at hhead
    | cons a rest =>
      rw [hπ] at hhead hpath hlc
      have ha : a = P[js + 1]'hjs1 := Option.some.inj hhead
      subst ha
      refine ⟨P[js]'(by omega) :: P[js + 1]'hjs1 :: rest, rfl, ⟨hh.1, hpath⟩, ?_⟩
      rw [D.lightCount_cons_heavy hh, hlc]

/-- **Theorem `thm:LZSE_random_access` (`main.tex:454-457, 622-658`)**:
Given any LZSE factorization `F` of a string `T = F.expand`, `LZSERandomAccess.build F`:
1. Uses `O(z_se)` space (`totalIBSTNodes ≤ 3 * F.size`).
2. Is constructed in `O(z_se)` time (`buildOps ≤ 84 * F.size + 6`).
3. Answers any random-access query `p < F.expand.length` with the exact character `F.expand[p]`
   in `≤ 21 * Nat.log 2 F.expand.length + 6` steps (`O(log n)` time). -/
theorem lzse_random_access {α : Type*} (F : LZSEFactorization α) :
    let ra := build F
    ra.totalIBSTNodes ≤ 3 * F.size ∧
    ra.buildOps ≤ 84 * F.size + 6 ∧
    ∀ (p : ℕ) (hp : p < F.expand.length),
      (ra.access p).1 = some (F.expand[p]'hp) ∧
      (ra.access p).2 ≤ 21 * Nat.log 2 F.expand.length + 6 := by
  set ra := build F
  set cpd := F.computeSymCPD
  have hcpd := F.computeSymCPD_spec
  have hns_len : ∀ i : Fin F.size, cpd.ns i = F.factorLen i.1 := fun i ↦
    (hcpd.1 i).trans (F.derivationDAG_ns_eq_factorLen i)
  have hposArr := buildPosLArr_spec F cpd.ns hns_len F.size le_rfl
  have hra_posL : ∀ t ≤ F.size, ra.posL t = F.posL t := hposArr.1
  have hpos_mono : ∀ i < F.size, ra.posL i < ra.posL (i + 1) := by
    intro i hi
    have h1 : ra.posL i = F.posL i := hposArr.1 i (le_of_lt hi)
    have h2 : ra.posL (i + 1) = F.posL (i + 1) := hposArr.1 (i + 1) (Nat.succ_le_of_lt hi)
    rw [h1, h2, F.posL_succ, F.posR_eq_posL_add]
    have := F.factorLen_pos hi; omega
  have hpaths_ok : ∀ P ∈ cpd.paths, P ≠ [] ∧
      ∀ j (hj : j + 1 < P.length), F.derivationEdge P[j] P[j + 1] := by
    intro P hP
    rcases hcpd.2.2.2.1 P hP with ⟨hne, hheavy, _, _⟩
    exact ⟨hne, fun j hj ↦ (F.mem_derivationDAG_adj _ _).mp (hheavy j hj).1⟩
  have hpIBST := buildPathIBSTsAux_spec F cpd.paths hpaths_ok
  have hgIBST_ops := IBSTIndex.build_ops_le hpos_mono
  refine ⟨?_, ?_, ?_⟩
  · -- Space bound: `totalIBSTNodes ≤ 3 * F.size`
    have h1 : ((buildPathIBSTsAux F cpd.paths).1.map fun hp ↦ hp.cnt).sum ≤
        2 * cpd.paths.flatten.length := hpIBST.2.1
    have h2 : cpd.paths.flatten.length = F.size := hcpd.2.2.2.2.2.1
    change F.size + ((buildPathIBSTsAux F cpd.paths).1.map fun hp ↦ hp.cnt).sum ≤ 3 * F.size
    omega
  · -- Construction time bound: `buildOps ≤ 84 * F.size + 6`
    have h1 : cpd.buildOps = 12 * F.size + 3 := hcpd.2.2.2.2.2.2
    have h2 : (buildPosLArr F cpd.ns F.size le_rfl).2 = F.size := hposArr.2
    have h3 : (buildPathIBSTsAux F cpd.paths).2 ≤ 45 * cpd.paths.flatten.length := hpIBST.2.2
    have h4 : cpd.paths.flatten.length = F.size := hcpd.2.2.2.2.2.1
    change cpd.buildOps + (buildPosLArr F cpd.ns F.size le_rfl).2 + F.size +
      (IBSTIndex.build F.size ra.posL).buildOps + 9 * F.size +
      (buildPathIBSTsAux F cpd.paths).2 ≤ 84 * F.size + 6
    omega
  · -- Query correctness & `O(log n)` step bound
    -- Inductive invariant for `accessLoop u r fuel`:
    have hloop : ∀ (k : ℕ) (u : Fin F.size) (r fuel : ℕ) (hr : r < F.factorLen u.1),
        u.1 = k → u.1 < fuel →
        ∃ π : List (Fin F.size), π.head? = some u ∧ F.derivationDAG.IsPath π ∧
          (ra.accessLoop u r fuel).1 = some (F.restore u.1 u.2 r hr) ∧
          (ra.accessLoop u r fuel).2 ≤
            10 * F.derivationDAG.lightCount π + 4 + Nat.log 2 (F.factorLen u.1) := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro u r fuel hr huk hfuel
        cases fuel with
        | zero => omega
        | succ fuel =>
          unfold accessLoop
          have hu_get : ra.factors[u.1]? = some (F.factors[u.1]'u.2) :=
            List.getElem?_eq_getElem u.2
          rw [hu_get]
          cases hc : F.factors[u.1]'u.2 with
          | char c =>
            refine ⟨[u], rfl, trivial, ?_, by simp⟩
            have hrc : F.restore u.1 u.2 r hr = c := by
              rw [F.restore_eq_getElem u.2 hr, (F.getElem_expand_of_pos u.2 hr).2]
              have hr0 : r = 0 := by have := F.factorLen_char u.2 hc; omega
              subst hr0; simp [F.factorStr_char u.2 hc]
            rw [hrc]
          | copy lu ru =>
            rcases hcpd.2.2.2.2.1 u with ⟨hpid, hpos, hu_eq⟩
            set P := cpd.paths[cpd.pathIdx u]'hpid
            have hu_eq' : P[cpd.posInPath u]'hpos = u := hu_eq
            have hP_mem : P ∈ cpd.paths := List.getElem_mem hpid
            rcases hcpd.2.2.2.1 P hP_mem with ⟨hP_ne, hP_heavy, hP_last, _⟩
            have hP_edge : ∀ j (hj : j + 1 < P.length), F.derivationEdge P[j] P[j + 1] :=
              fun j hj ↦ (F.mem_derivationDAG_adj _ _).mp (hP_heavy j hj).1
            have hhp_get : ra.pathIBSTs[ra.cpd.pathIdx u]? = some (HeavyPathIndex.build F P) := by
              change (buildPathIBSTsAux F cpd.paths).1[cpd.pathIdx u]? = _
              rw [hpIBST.1, List.getElem?_map, List.getElem?_eq_getElem hpid]
              rfl
            have hskip_all := HeavyPathIndex.build_and_skip_spec F P hP_ne hP_edge
            set hp := HeavyPathIndex.build F P
            have hskip := hskip_all.2.2 (cpd.posInPath u) hpos r (by simpa only [hu_eq'] using hr)
            rcases hskip with ⟨hje, hre, exitLen, hjs_le, hexit_pos, hexit_le, hrest_eq, hkind, hs1⟩
            set res := hp.skip (cpd.posInPath u) r
            set je := res.1.1
            set re := res.1.2.1
            set kind := res.1.2.2
            set u' := P[je]'hje
            have hhp_path : hp.path = P := rfl
            have hu'_get : hp.path[je]? = some u' := List.getElem?_eq_getElem hje
            have hrest_u : F.restore u.1 u.2 r hr = F.restore u'.1 u'.2 re hre := by
              convert hrest_eq using 1
              · simp [hu_eq']
            have hfac_u' : ra.factors[u'.1]? = some (F.factors[u'.1]'u'.2) :=
              List.getElem?_eq_getElem u'.2
            have hs1' : res.2 ≤ 4 + Nat.log 2 (F.factorLen u.1 / exitLen) := by
              simpa only [hu_eq'] using hs1
            have hskip_eq : hp.skip (ra.cpd.posInPath u) r = ((je, re, kind), res.2) := rfl
            simp only [hhp_get, hskip_eq, hu'_get, hfac_u']
            clear hskip_eq
            cases hcu' : F.factors[u'.1]'u'.2 with
            | char c =>
              -- Char-factor exit guard (`main.tex:628-634`): return `c` immediately!
              rcases heavy_prefix_path F.derivationDAG P hP_heavy hjs_le hje (tail := [])
                (Or.inl rfl) trivial with ⟨π, hhead, hpath, hlc⟩
              refine ⟨π, by rwa [hu_eq] at hhead, hpath, ?_, ?_⟩
              · have hrc : F.restore u'.1 u'.2 re hre = c := by
                  rw [F.restore_eq_getElem u'.2 hre, (F.getElem_expand_of_pos u'.2 hre).2]
                  have hr0 : re = 0 := by have := F.factorLen_char u'.2 hcu'; omega
                  simp [hr0, F.factorStr_char u'.2 hcu']
                rw [hrest_u, hrc]
              · have hdiv_le : F.factorLen u.1 / exitLen ≤ F.factorLen u.1 :=
                  Nat.div_le_self _ _
                have hlog := Nat.log_mono_right (b := 2) hdiv_le
                dsimp only
                omega
            | copy lu' ru' =>
              dsimp only
              have hlr' : lu' ≤ ru' ∧ ru' < u'.1 := by
                have := F.valid u'.1 u'.2; rwa [hcu'] at this
              -- Determine the exact factor-index range `[loF, hiF)` for `hintOpt`, prove it matches
              -- `exitLen`, and that any factor `v` inside it makes `(u', v)` a LIGHT edge!
              have hhint_data : ∃ (loF hiF : ℕ) (hlo_hi : loF < hiF) (hhi_z : hiF ≤ F.size),
                  (match (generalizing := false) kind with
                   | .left _ => ra.leftHint u'
                   | .right _ => ra.rightHint u'
                   | .bottom => ra.fullHint u') = some (ra.globalIBST.computeHint hlo_hi hhi_z) ∧
                  lu' ≤ loF ∧ hiF ≤ ru' + 1 ∧
                  ra.posL hiF - ra.posL loF = exitLen ∧
                  ra.posL loF ≤ ra.srcL u'.1 + re ∧ ra.srcL u'.1 + re < ra.posL hiF ∧
                  ∀ v : Fin F.size, loF ≤ v.1 → v.1 < hiF → ¬ F.derivationDAG.isHeavy u' v := by
                have hsrc_u' : ra.srcL u'.1 = F.posL lu' := by
                  have hget : F.factors[u'.1]? = some (.copy lu' ru') := by
                    rw [List.getElem?_eq_getElem u'.2, hcu']
                  change (match F.factors[u'.1]? with | some (.copy l _) => ra.posL l | _ => 0) = _
                  rw [hget]; exact hra_posL lu' (by omega)
                revert hkind
                cases kind with
                | left j =>
                  intro hkind
                  dsimp only
                  rcases hkind with ⟨rfl, hj1, hexit_eq, hq_lt⟩
                  set w := P[je + 1]'hj1
                  have hhw : F.derivationDAG.isHeavy u' w := hP_heavy je hj1
                  have hhc_u' : cpd.heavyChild u' = some w := (hcpd.2.2.1 u' w).mpr hhw
                  have hlu'_lt : lu' < w.1 := by
                    by_contra hge
                    have hle : w.1 ≤ lu' := by omega
                    have hpm := F.posL_mono hle
                    rw [F.srcL_copy u'.2 hcu'] at hq_lt
                    omega
                  refine ⟨lu', w.1, hlu'_lt, le_of_lt w.2, ?_, le_rfl, ?_, ?_, ?_, ?_, ?_⟩
                  · change (match F.factors[u'.1], cpd.heavyChild u' with
                      | .copy l _, some hc =>
                        if hok : l < hc.1 ∧ hc.1 ≤ F.size then
                          some (ra.globalIBST.computeHint hok.1 hok.2) else none
                      | _, _ => none) = _
                    simp only [hcu', hhc_u', hlu'_lt, le_of_lt w.2, and_self, ↓reduceDIte]
                  · rcases (F.mem_derivationDAG_adj u' w).mp hhw.1 with ⟨l1, r1, hc1, _, hr1⟩
                    rw [hcu'] at hc1; cases hc1; omega
                  · rw [hra_posL w.1 (le_of_lt w.2), hra_posL lu' (by omega), hexit_eq]
                    change F.posL w.1 - F.posL lu' = pathLeftExitLen F P je
                    have hge1 : P[je]? = some u' := List.getElem?_eq_getElem hje
                    have hge2 : P[je + 1]? = some w := List.getElem?_eq_getElem hj1
                    simp only [pathLeftExitLen, hge1, hge2, F.srcL_copy u'.2 hcu']
                  · rw [hra_posL lu' (by omega), hsrc_u']; omega
                  · rw [hra_posL w.1 (le_of_lt w.2), hsrc_u', ← F.srcL_copy u'.2 hcu']; exact hq_lt
                  · intro v _ hvw hhv
                    have heq := F.derivationDAG.symCPD_heavy_out_unique hhw hhv
                    have := congrArg Fin.val heq; omega
                | right j =>
                  intro hkind
                  dsimp only
                  rcases hkind with ⟨rfl, hj1, hexit_eq, hq_ge⟩
                  set w := P[je + 1]'hj1
                  have hhw : F.derivationDAG.isHeavy u' w := hP_heavy je hj1
                  have hhc_u' : cpd.heavyChild u' = some w := (hcpd.2.2.1 u' w).mpr hhw
                  have hw_lt : w.1 < ru' := by
                    by_contra hge
                    have hle : ru' + 1 ≤ w.1 + 1 := by omega
                    have hpm := F.posL_mono hle
                    rw [F.posL_succ, F.posL_succ] at hpm
                    have hsr := F.srcR_sub_srcL u'.2 hcu'
                    rw [F.srcR_copy u'.2 hcu'] at hsr
                    omega
                  refine ⟨w.1 + 1, ru' + 1, by omega, by omega, ?_, ?_, le_rfl, ?_, ?_, ?_, ?_⟩
                  · change (match F.factors[u'.1], cpd.heavyChild u' with
                      | .copy _ r, some hc =>
                        if hok : hc.1 + 1 < r + 1 ∧ r + 1 ≤ F.size then
                          some (ra.globalIBST.computeHint hok.1 hok.2) else none
                      | _, _ => none) = _
                    have hok : w.1 + 1 < ru' + 1 ∧ ru' + 1 ≤ F.size := ⟨by omega, by omega⟩
                    simp only [hcu', hhc_u', hok.1, hok.2, and_self, ↓reduceDIte]
                  · rcases (F.mem_derivationDAG_adj u' w).mp hhw.1 with ⟨l1, r1, hc1, hl1, _⟩
                    rw [hcu'] at hc1; cases hc1; omega
                  · rw [hra_posL (ru' + 1) (by omega), hra_posL (w.1 + 1) (by omega),
                      F.posL_succ, F.posL_succ, hexit_eq]
                    change F.posR ru' - F.posR w.1 = pathRightExitLen F P je
                    have hge1 : P[je]? = some u' := List.getElem?_eq_getElem hje
                    have hge2 : P[je + 1]? = some w := List.getElem?_eq_getElem hj1
                    simp only [pathRightExitLen, hge1, hge2, F.srcR_copy u'.2 hcu']
                  · rw [hra_posL (w.1 + 1) (by omega), F.posL_succ, hsrc_u',
                      ← F.srcL_copy u'.2 hcu']
                    exact hq_ge
                  · rw [hra_posL (ru' + 1) (by omega), F.posL_succ, hsrc_u',
                      ← F.srcL_copy u'.2 hcu', ← F.srcR_copy u'.2 hcu']
                    have hsr := F.srcR_sub_srcL u'.2 hcu'; omega
                  · intro v hvw _ hhv
                    have heq := F.derivationDAG.symCPD_heavy_out_unique hhw hhv
                    have := congrArg Fin.val heq; omega
                | bottom =>
                  intro hkind
                  dsimp only
                  rcases hkind with ⟨hje_last, hexit_eq⟩
                  refine ⟨lu', ru' + 1, by omega, by omega, ?_, le_rfl, le_rfl, ?_, ?_, ?_, ?_⟩
                  · change (match F.factors[u'.1] with
                      | .copy l r =>
                        if hok : l < r + 1 ∧ r + 1 ≤ F.size then
                          some (ra.globalIBST.computeHint hok.1 hok.2) else none
                      | .char _ => none) = _
                    have hok : lu' < ru' + 1 ∧ ru' + 1 ≤ F.size := ⟨by omega, by omega⟩
                    simp only [hcu', hok.1, hok.2, and_self, ↓reduceDIte]
                  · rw [hra_posL (ru' + 1) (by omega), hra_posL lu' (by omega), F.posL_succ,
                      ← F.srcL_copy u'.2 hcu', ← F.srcR_copy u'.2 hcu', hexit_eq]
                    exact (F.srcR_sub_srcL u'.2 hcu').1
                  · rw [hra_posL lu' (by omega), hsrc_u']; omega
                  · rw [hra_posL (ru' + 1) (by omega), F.posL_succ, hsrc_u',
                      ← F.srcL_copy u'.2 hcu', ← F.srcR_copy u'.2 hcu']
                    have hsr := F.srcR_sub_srcL u'.2 hcu'; omega
                  · intro v _ _ hhv
                    have hlast_eq : P.getLast hP_ne = u' := by
                      rw [List.getLast_eq_getElem]; congr 1; exact hje_last.symm
                    exact hP_last hP_ne v (hlast_eq ▸ hhv)
              rcases hhint_data with
                ⟨loF, hiF, hlo_hi, hhi_z, hhint_eq, hlu_lo, hhi_ru, hspan_F, hq_loF, hq_hiF, hlight⟩
              rw [hhint_eq]
              dsimp only
              set q' := ra.srcL u'.1 + re
              rcases IBSTIndex.searchWithHint_spec hpos_mono hlo_hi hhi_z hq_loF hq_hiF with
                ⟨v, hv_res, hv_lo, hv_hi, hv_ql, hv_qr, hv_steps⟩
              have hv_pair : ra.globalIBST.searchWithHint (ra.globalIBST.computeHint hlo_hi hhi_z)
                  q' = (some v, (ra.globalIBST.searchWithHint
                    (ra.globalIBST.computeHint hlo_hi hhi_z) q').2) := Prod.ext hv_res rfl
              rw [hv_pair]
              dsimp only
              have hv_len : ra.posL (v.1 + 1) - ra.posL v.1 = F.factorLen v.1 := by
                rw [hra_posL (v.1 + 1) (Nat.succ_le_of_lt v.2), hra_posL v.1 (le_of_lt v.2),
                  F.posL_succ, F.posR_eq_posL_add]
                omega
              set rv := q' - ra.posL v.1
              have hrv : rv < F.factorLen v.1 := by omega
              have hu'_le_u : u'.1 ≤ u.1 := by
                -- Along a path in the DAG, factor indices strictly decrease
                have hdec : ∀ d a b (hb : b < P.length) (hle : a ≤ b), b - a = d →
                    (P[b]'hb).1 ≤ (P[a]'(lt_of_le_of_lt hle hb)).1 := by
                  intro d
                  induction d with
                  | zero =>
                    intro a b hb hle hd
                    have hab : a = b := by omega
                    subst hab
                    exact le_rfl
                  | succ d ih' =>
                    intro a b hb hle hd
                    have h1 := ih' (a + 1) b hb (by omega) (by omega)
                    have h2 := F.derivationEdge_lt (hP_edge a (by omega))
                    omega
                simpa only [hu_eq'] using
                  hdec (je - cpd.posInPath u) (cpd.posInPath u) je hje hjs_le rfl
              have hv_lt_u' : v.1 < u'.1 := by omega
              have hrec := ih v.1 (by omega) v rv fuel hrv rfl (by omega)
              rcases hrec with ⟨π_v, hhead_v, hpath_v, hval_v, hsteps_v⟩
              -- Connect `π_v` via the light edge `u' → v` and heavy prefix `u ⇝ u'`!
              have hu'v_adj : v ∈ F.derivationDAG.adj u' := by
                rw [F.mem_derivationDAG_adj]; exact ⟨lu', ru', hcu', by omega, by omega⟩
              have hu'v_light : ¬ F.derivationDAG.isHeavy u' v := hlight v hv_lo hv_hi
              have hpath_u'v : F.derivationDAG.IsPath (u' :: π_v) := by
                cases hπ : π_v with
                | nil => rw [hπ] at hhead_v; simp at hhead_v
                | cons a rest =>
                  rw [hπ] at hhead_v hpath_v
                  have ha : a = v := Option.some.inj hhead_v
                  subst ha; exact ⟨hu'v_adj, hpath_v⟩
              have hlc_u'v : F.derivationDAG.lightCount (u' :: π_v) =
                  1 + F.derivationDAG.lightCount π_v := by
                cases hπ : π_v with
                | nil => rw [hπ] at hhead_v; simp at hhead_v
                | cons a rest =>
                  rw [hπ] at hhead_v
                  have ha : a = v := Option.some.inj hhead_v
                  subst ha; exact F.derivationDAG.lightCount_cons_light hu'v_light
              rcases heavy_prefix_path F.derivationDAG P hP_heavy hjs_le hje (tail := π_v)
                (Or.inr ⟨v, hhead_v, hu'v_adj⟩) hpath_u'v with ⟨π, hhead_π, hpath_π, hlc_π⟩
              refine ⟨π, by rwa [hu_eq] at hhead_π, hpath_π, ?_, ?_⟩
              · -- Value correctness: `F.restore u r = F.restore u' re = F.restore v rv`
                rw [hval_v, hrest_u]
                congr 1
                rw [F.restore_eq_getElem u'.2 hre, F.restore_eq_getElem v.2 hrv]
                have h1 := (F.getElem_expand_of_pos u'.2 hre).2
                have h2 := (F.getElem_expand_of_pos v.2 hrv).2
                rw [h1, h2]
                have hcr : (F.factorStr u'.1)[re]'hre =
                    (F.concatRange lu' ru')[re]'(by
                      rw [← F.factorStr_copy u'.2 hcu']; exact hre) := by
                  simp only [F.factorStr_copy u'.2 hcu']
                rw [hcr]
                have hce := (F.getElem_concatRange hlr'.1 (lt_trans hlr'.2 u'.2)
                  (by rw [← F.factorStr_copy u'.2 hcu']; exact hre)).2
                rw [hce, ← h2]
                congr 1
                have hpos_v : ra.posL v.1 = F.posL v.1 := hposArr.1 v.1 (le_of_lt v.2)
                have hsrc_u' : ra.srcL u'.1 = F.posL lu' := by
                  have hget : F.factors[u'.1]? = some (.copy lu' ru') := by
                    rw [List.getElem?_eq_getElem u'.2, hcu']
                  change (match F.factors[u'.1]? with | some (.copy l _) => ra.posL l | _ => 0) = _
                  rw [hget]; exact hposArr.1 lu' (by omega)
                omega
              · -- Telescoping log step bound!
                rw [hspan_F, hv_len] at hv_steps
                have hv_steps' :
                    (ra.globalIBST.searchWithHint (ra.globalIBST.computeHint hlo_hi hhi_z) q').2 ≤
                      4 + Nat.log 2 (exitLen / F.factorLen v.1) := hv_steps
                have hlc_π' : F.derivationDAG.lightCount π =
                    1 + F.derivationDAG.lightCount π_v := hlc_π.trans hlc_u'v
                have hv_pos : 0 < F.factorLen v.1 := F.factorLen_pos v.2
                have hv_le_exit : F.factorLen v.1 ≤ exitLen := by
                  have h1 := mono_of_step hpos_mono hv_lo (by omega)
                  have h2 := mono_of_step hpos_mono (show v.1 + 1 ≤ hiF by omega) hhi_z
                  omega
                have hexit_le' : exitLen ≤ F.factorLen u.1 := by
                  simpa only [hu_eq'] using hexit_le
                have htele1 := nat_log2_div_add_le hv_pos hv_le_exit hexit_le'
                have htele2 := nat_log2_div_add_le (a := F.factorLen u.1) (b := F.factorLen v.1)
                  (c := 1) (by omega) hv_pos (le_trans hv_le_exit hexit_le')
                simp only [Nat.div_one] at htele2
                omega
    -- Top-level access bound
    intro p hp
    have hql : ra.posL 0 ≤ p := by rw [hra_posL 0 (Nat.zero_le _)]; simp
    have hqr : p < ra.posL F.size := by rw [hra_posL F.size le_rfl, F.posL_size]; exact hp
    rcases IBSTIndex.search_spec hpos_mono hql hqr with ⟨u, hu_res, hu_ql, hu_qr, hu_steps⟩
    have hgl_steps : (ra.globalIBST.search p).2 ≤
        1 + Nat.log 2 ((ra.posL F.size - ra.posL 0) / (ra.posL (u.1 + 1) - ra.posL u.1)) :=
      hu_steps
    unfold access
    have hu_pair : ra.globalIBST.search p = (some u, (ra.globalIBST.search p).2) :=
      Prod.ext hu_res rfl
    rw [hu_pair]
    dsimp only
    have hu_posL : ra.posL u.1 = F.posL u.1 := hra_posL u.1 (le_of_lt u.2)
    have hu_len : ra.posL (u.1 + 1) - ra.posL u.1 = F.factorLen u.1 := by
      rw [hra_posL (u.1 + 1) (Nat.succ_le_of_lt u.2), hu_posL, F.posL_succ, F.posR_eq_posL_add]
      omega
    have hr : p - ra.posL u.1 < F.factorLen u.1 := by omega
    rcases hloop u.1 u (p - ra.posL u.1) (F.size + 1) hr rfl (by omega) with
      ⟨π, _, hpath, hval, hsteps⟩
    refine ⟨?_, ?_⟩
    · rw [hval, F.restore_eq_getElem u.2 hr]
      congr 1; congr 1; omega
    · have hlight_le : F.derivationDAG.lightCount π ≤ 2 * Nat.log 2 F.expand.length :=
        le_trans (F.derivationDAG.symCPD_lightCount_le hpath)
          (Nat.mul_le_mul_left 2 (Nat.log_mono_right F.derivationDAG_totalMaxPaths_le))
      have hspan0 : ra.posL F.size - ra.posL 0 = F.expand.length := by
        rw [hra_posL F.size le_rfl, hra_posL 0 (Nat.zero_le _), F.posL_size, F.posL_zero,
          Nat.sub_zero]
      rw [hspan0, hu_len] at hgl_steps
      have hu_pos : 0 < F.factorLen u.1 := F.factorLen_pos u.2
      have hu_le_n : F.factorLen u.1 ≤ F.expand.length := by
        have h1 := F.posL_mono (Nat.succ_le_of_lt u.2)
        rw [F.posL_size, F.posL_succ, F.posR_eq_posL_add] at h1
        omega
      have htele := nat_log2_div_add_le (a := F.expand.length) (b := F.factorLen u.1) (c := 1)
        (by omega) hu_pos hu_le_n
      simp only [Nat.div_one] at htele
      omega

end LZSERandomAccess

/-! ### Compiling witness for Algorithm 1 char-factor exit edge case (`main.tex:628-634`) -/

/-- Witness LZSE factorization `F = (char true, copy 0 0)` expanding to `[true, true]`.
In its derivation DAG, the edge `F_1 → F_0` is heavy (`n_s(1) = n_s(0) = 1`,
`n_e(1) = n_e(0) = 1`), so the heavy path containing copy factor `F_1` terminates directly at
char factor `F_0`. Thus in Algorithm 1 (`main.tex:628-634`), the exit factor `F_t'` returned by
`heavy_skip` is already a char factor, requiring an early return before calling `jump`. -/
def algo1CharExitExample : LZSEFactorization Bool where
  factors := [.char true, .copy 0 0]
  valid := by
    intro i hi
    match i with
    | 0 => trivial
    | 1 => exact ⟨le_rfl, by omega⟩

theorem algo1_char_exit_witness :
    algo1CharExitExample.expand = [true, true] ∧
    algo1CharExitExample.derivationDAG.isHeavy ⟨1, by decide⟩ ⟨0, by decide⟩ ∧
    ((LZSERandomAccess.build algo1CharExitExample).access 1).1 = some true := by
  have h0 : algo1CharExitExample.factorStr 0 = [true] :=
    algo1CharExitExample.factorStr_char (by decide) rfl
  have h1 : algo1CharExitExample.factorStr 1 = [true] := by
    rw [algo1CharExitExample.factorStr_copy (by decide) rfl,
      algo1CharExitExample.concatRange_self, h0]
  have hlen_exp : algo1CharExitExample.expand.length = 2 := by
    rw [LZSEFactorization.length_expand]
    change ∑ i ∈ Finset.range 2, algo1CharExitExample.factorLen i = 2
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp [LZSEFactorization.factorLen_eq_length_factorStr, h0, h1]
  have hexp : algo1CharExitExample.expand = [true, true] := by
    apply List.ext_getElem (by rw [hlen_exp]; rfl)
    intro p hp1 hp2
    match p with
    | 0 =>
      have hg := (algo1CharExitExample.getElem_expand_of_pos (i := 0) (r := 0)
        (by decide) (by rw [LZSEFactorization.factorLen_eq_length_factorStr, h0]; decide)).2
      simpa [LZSEFactorization.posL_zero, h0] using hg
    | 1 =>
      have hpos1 : algo1CharExitExample.posL 1 = 1 := by
        rw [algo1CharExitExample.posL_succ, algo1CharExitExample.posR_eq_posL_add,
          algo1CharExitExample.posL_zero, LZSEFactorization.factorLen_eq_length_factorStr, h0]; rfl
      have hg := (algo1CharExitExample.getElem_expand_of_pos (i := 1) (r := 0)
        (by decide) (by rw [LZSEFactorization.factorLen_eq_length_factorStr, h1]; decide)).2
      simpa [hpos1, h1] using hg
  have h10 : (⟨0, by decide⟩ : Fin algo1CharExitExample.size) ∈
      algo1CharExitExample.derivationDAG.adj ⟨1, by decide⟩ := by
    rw [algo1CharExitExample.mem_derivationDAG_adj]
    exact ⟨0, 0, rfl, le_rfl, le_rfl⟩
  have hns0 : algo1CharExitExample.derivationDAG.ns ⟨0, by decide⟩ = 1 := by
    rw [algo1CharExitExample.derivationDAG_ns_eq_factorLen]
    exact algo1CharExitExample.factorLen_char (by decide) rfl
  have hns1 : algo1CharExitExample.derivationDAG.ns ⟨1, by decide⟩ = 1 := by
    rw [algo1CharExitExample.derivationDAG_ns_eq_factorLen,
      algo1CharExitExample.factorLen_copy (by decide) rfl]
    simp only [Finset.Icc_self, Finset.sum_singleton]
    exact algo1CharExitExample.factorLen_char (by decide) rfl
  have hin1 : algo1CharExitExample.derivationDAG.inAdj ⟨1, by decide⟩ = ∅ := by
    ext u
    simp only [FinDAG.mem_inAdj, Finset.notMem_empty, iff_false]
    intro h
    have hlt : 1 < u.1 := algo1CharExitExample.derivationDAG.acyclic u ⟨1, by decide⟩ h
    have hu2 : u.1 < 2 := u.2
    omega
  have hin0 : algo1CharExitExample.derivationDAG.inAdj ⟨0, by decide⟩ = {⟨1, by decide⟩} := by
    ext u
    simp only [FinDAG.mem_inAdj, Finset.mem_singleton]
    constructor
    · intro h
      have hlt : 0 < u.1 := algo1CharExitExample.derivationDAG.acyclic u ⟨0, by decide⟩ h
      have hu2 : u.1 < 2 := u.2
      exact Fin.ext (show u.1 = 1 by omega)
    · rintro rfl; exact h10
  have hne1 : algo1CharExitExample.derivationDAG.ne ⟨1, by decide⟩ = 1 :=
    algo1CharExitExample.derivationDAG.ne_source hin1
  have hne0 : algo1CharExitExample.derivationDAG.ne ⟨0, by decide⟩ = 1 := by
    rw [algo1CharExitExample.derivationDAG.ne_nonempty (by rw [hin0]; simp), hin0,
      Finset.sum_singleton, hne1]
  have hheavy : algo1CharExitExample.derivationDAG.isHeavy ⟨1, by decide⟩ ⟨0, by decide⟩ :=
    ⟨h10, by rw [hns1, hns0], by rw [hne1, hne0]⟩
  have hacc := (LZSERandomAccess.lzse_random_access algo1CharExitExample).2.2 1
    (by rw [hexp]; decide)
  refine ⟨hexp, hheavy, ?_⟩
  simpa [hexp] using hacc.1

end

end Papers.arxiv_2506_20107
