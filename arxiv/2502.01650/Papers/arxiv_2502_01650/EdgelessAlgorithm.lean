module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Edward Tisdell, "Solving infinitary
   Rubik's cubes", arXiv:2502.01650, https://arxiv.org/abs/2502.01650v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.SetTheory.Cardinal.Ordinal
public import Papers.arxiv_2502_01650.ParallelMoves
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Ordinal.Arithmetic
import all Papers.arxiv_2502_01650.TransfiniteSeq

/-!
# Infinitary Rubik's Cubes: Countable Edgeless Algorithm and $\omega^2$ God's Number

Section 5 (part 3) of Tisdell (`arXiv:2502.01650v1`) under standard Lean axioms: target-relative
finite single-cluster and center transitions (`exists_finSeq_cluster_target`,
`exists_finSeq_align_center_target`), countable-indexed ordinal concatenation
(`BasicSeq.omegaConcat`), the countable target-access algorithm (`lemma_std_access`), solvability
of every legal accessible configuration of the countable edgeless cube in at most $\omega^2$ moves
(`thm_edgeless_countable_solution`, `thm_edgeless_aleph0_solution`), and the $\omega^2$ upper
bound on God's number (`cor_edgeless_godsNumber`, `cor_edgelessCube_godsNumber`).

## Main declarations
* `Papers.arxiv_2502_01650.exists_finSeq_cluster_target`,
  `Papers.arxiv_2502_01650.exists_finSeq_align_center_target`: target-relative finite cluster and
  center-alignment transitions.
* `Papers.arxiv_2502_01650.BasicSeq.prefixLen`, `Papers.arxiv_2502_01650.BasicSeq.stageTrace`,
  `Papers.arxiv_2502_01650.BasicSeq.omegaConcat`,
  `Papers.arxiv_2502_01650.BasicSeq.omegaConcat_len_le`,
  `Papers.arxiv_2502_01650.BasicSeq.omegaConcat_act_of_stabilizes`: $\omega$-indexed sequence
  concatenation, length bound, and pointwise stabilization limit theorem.
* `Papers.arxiv_2502_01650.lemma_std_access`: **Lemma 18** (`lemma:std_access`) — every
  standard face-twist-invariant configuration is accessible from any standard configuration in at
  most $\omega^2$ moves when `L` is countable.
* `Papers.arxiv_2502_01650.thm_edgeless_countable_solution`,
  `Papers.arxiv_2502_01650.thm_edgeless_aleph0_solution`,
  `Papers.arxiv_2502_01650.cor_edgeless_godsNumber`,
  `Papers.arxiv_2502_01650.cor_edgelessCube_godsNumber`: **Theorem 16** and **Corollary 17**
  (`thm:edgeless_countable_solution`, `cor:GN_edgeless`).

## Source correspondence
* `thm:edgeless_countable_solution` (`arXiv:2502.01650v1`, Section 5, lines 582–607): countable
  edgeless solution in at most $\omega^2$ moves.
* `cor:GN_edgeless` (`arXiv:2502.01650v1`, Section 5, lines 692–695): God's number bound $\le
  \omega^2$.
* `lemma:std_access` (`arXiv:2502.01650v1`, Section 5, lines 703–714): target-relative access to
  $\mathfrak{S}^{\mathrm{face}}$ from $\mathfrak{S}$ in at most $\omega^2$ moves.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2502_01650

open Cardinal

universe u v

/-! ### 1. Target-Relative Finite Single-Cluster and Center Transitions -/

private theorem perm_inv_eq {α : Type*} {σ : Equiv.Perm α} {x y : α} (h : σ y = x) :
    σ⁻¹ x = y := by rw [← h]; exact σ.symm_apply_apply y

private theorem eq_mkFront_of_coords {p : Parity} {L : Type u} {c : Cell p .edgeless L}
    {x y : Layer p L} (hf : c.face = Face.front) (hx : c.coord .x = .inner x)
    (hy : c.coord .y = .inner y) : c = Cell.mkFront x y := by
  apply Cell.ext_coord_edgeless; ext i
  cases i with
  | x => exact hx
  | y => exact hy
  | z => rw [← Face.front_axis, ← hf, c.coord_face, hf]; rfl

private theorem not_isCenter_mkFront_of_isPos {p : Parity} {L : Type u} {x : Layer p L}
    (hx : x.IsPos) (y : Layer p L) : ¬ (Cell.mkFront (k := .edgeless) x y).IsCenter := fun hc ↦ by
  have hz : ((Cell.mkFront (k := .edgeless) x y).coord .x).IsZero := hc .x (by simp)
  rw [Cell.mkFront_coord_x, ExtCoord.isZero_inner, Layer.isZero_def] at hz
  have hgx := (Layer.isPos_def x).mp hx; omega

private theorem inFrontUpperRight_mkFront {p : Parity} {L : Type u} {x y : Layer p L}
    (hx : x.IsPos) (hy : y.IsNonneg) :
    (Cell.mkFront (k := .edgeless) x y).InFrontUpperRight :=
  (Cell.inFrontUpperRight_def _).mpr ⟨rfl, (ExtCoord.isPos_inner x).mpr hx,
    (ExtCoord.isNonneg_inner y).mpr hy, not_isCenter_mkFront_of_isPos hx y⟩

private theorem finSeqPerm_reverse_map_inv {p : Parity} {k : CubeKind} {L : Type u}
    (l : FinTwistSeq p k L) :
    finSeqPerm (l.reverse.map BasicTwist.inv) = (finSeqPerm l)⁻¹ := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    rw [List.reverse_cons, List.map_append, List.map_singleton, finSeqPerm_append,
      finSeqPerm_cons, finSeqPerm_nil, one_mul, BasicTwist.toPerm_inv, ih, finSeqPerm_cons,
      mul_inv_rev]

private theorem isCenter_finSeqPerm_of_isCenter {p : Parity} {k : CubeKind} {L : Type u}
    (l : FinTwistSeq p k L) {d : Cell p k L} (hd : d.IsCenter) : (finSeqPerm l d).IsCenter := by
  induction l generalizing d with
  | nil => simpa using hd
  | cons t ts ih =>
    rw [finSeqPerm_cons, Equiv.Perm.mul_apply]
    have htd : (t.toPerm d).IsCenter := by
      have hm : t.toPerm d ∈ clusterSet d := t.toPerm_mem_clusterSet d
      rwa [clusterSet_eq_centers_of_isCenter hd] at hm
    exact ih htd

/-- **Target-relative finite single-cluster transition**: given legal configurations `f₀` and
`fTarget` whose `c`-clusters both satisfy `HasFourPerColor` (for a non-center `c₀` with Front
Upper-Right representative `c` at `(α, β, +∞)`), there is a finite twist sequence `l` using only
face twists and slice twists in `±α, ±β` transforming `f₀` to `fTarget` on `clusterSet c₀` while
fixing all cells outside `clusterSet c₀`. -/
theorem exists_finSeq_cluster_target {p : Parity} {L : Type u}
    {f₀ fTarget : Config p .edgeless L} (hf₀ : f₀.IsLegal) (hfT : fTarget.IsLegal)
    {c₀ c : Cell p .edgeless L} (hc_mem : c ∈ clusterSet c₀) (hc_fur : c.InFrontUpperRight)
    {α β : Layer p L} (hx : c.coord .x = .inner α) (hy : c.coord .y = .inner β)
    (h4₀ : (clusterPatternOf f₀ c).HasFourPerColor)
    (h4T : (clusterPatternOf fTarget c).HasFourPerColor) :
    ∃ l : FinTwistSeq p .edgeless L,
      (∀ t ∈ l, t.slice.IsExtreme ∨ t.slice = .inner α ∨ t.slice = .inner (-α) ∨
        t.slice = .inner β ∨ t.slice = .inner (-β)) ∧
      (∀ d ∈ clusterSet c₀, (BasicSeq.ofList l).act f₀ d = fTarget d) ∧
      (∀ d, d ∉ clusterSet c₀ → (BasicSeq.ofList l).act f₀ d = f₀ d) := by
  have hc_eq_set : clusterSet c = clusterSet c₀ := clusterSet_eq_iff.mpr hc_mem
  have hc_def := (Cell.inFrontUpperRight_def c).mp hc_fur
  have hα : α.IsPos := (ExtCoord.isPos_inner α).mp (hx ▸ hc_def.2.1)
  have hβ : β.IsNonneg := (ExtCoord.isNonneg_inner β).mp (hy ▸ hc_def.2.2.1)
  have hc_mk : c = Cell.mkFront α β := eq_mkFront_of_coords hc_def.1 hx hy
  obtain ⟨π, hπ_alt, hπ⟩ := exists_alternating_of_hasFourPerColor_pair h4₀ h4T
  obtain ⟨T, _, hsol⟩ := exists_clusterMovePerm_of_alternating.{u} (p := p) π hπ_alt
  refine ⟨T.instantiate α β, fun _ ht ↦ ClusterMoveTemplate.slice_of_mem_instantiate ht,
    fun d hd ↦ ?_, fun d hd ↦ ?_⟩
  · rw [← hc_eq_set, hc_mk] at hd; obtain ⟨g, rfl⟩ := mem_clusterSet_iff.mp hd
    rw [act_ofList_eq_permAct, permAct_apply]
    have hperm := hsol.perm_eq α β hα hβ (π⁻¹ g)
    have hpi : π (π⁻¹ g) = g := by rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    rw [hpi] at hperm
    rw [perm_inv_eq hperm, ← hc_mk, eq_some_clusterPatternOf_of_isLegal hf₀ c (π⁻¹ g), hπ g,
      ← eq_some_clusterPatternOf_of_isLegal hfT c g]
  · rw [← hc_eq_set, hc_mk] at hd
    rw [act_ofList_eq_permAct, permAct_apply, perm_inv_eq (hsol.fixes_outside α β d hα hβ hd)]

/-- **Target-relative finite center alignment**: given two standard configurations `f₀` and
`fTarget`, there is a finite twist sequence `l` using only central zero-slice twists whose action
matches `f₀` to `fTarget` on every center cell. -/
theorem exists_finSeq_align_center_target {p : Parity} {L : Type u}
    {f₀ fTarget : Config p .edgeless L} (hf₀ : f₀.IsStandard) (hfT : fTarget.IsStandard) :
    ∃ l : FinTwistSeq p .edgeless L,
      (∀ t ∈ l, t.slice.IsZero) ∧
      ∀ d : Cell p .edgeless L, d.IsCenter → (BasicSeq.ofList l).act f₀ d = fTarget d := by
  obtain ⟨l₀, hl₀_zero, hl₀_act⟩ := exists_finSeq_align_center hf₀
  obtain ⟨l₁, hl₁_zero, hl₁_act⟩ := exists_finSeq_align_center hfT
  let l₁' : FinTwistSeq p .edgeless L := l₁.reverse.map BasicTwist.inv
  refine ⟨l₀ ++ l₁', fun t ht ↦ ?_, fun d hd ↦ ?_⟩
  · rcases List.mem_append.mp ht with ht₀ | ht₁
    · exact hl₀_zero t ht₀
    · obtain ⟨t₁, ht₁_mem, rfl⟩ := List.mem_map.mp ht₁
      rw [BasicTwist.inv_slice]; exact hl₁_zero t₁ (List.mem_reverse.mp ht₁_mem)
  · rw [BasicSeq.ofList_append, BasicSeq.act_concat, act_ofList_eq_permAct, permAct_apply,
      finSeqPerm_reverse_map_inv, inv_inv]
    have hd' : (finSeqPerm l₁ d).IsCenter := isCenter_finSeqPerm_of_isCenter l₁ hd
    rw [hl₀_act (finSeqPerm l₁ d) hd']
    have hback := hl₁_act (finSeqPerm l₁ d) hd'
    rw [act_ofList_eq_permAct, permAct_apply, Equiv.Perm.inv_def,
      (finSeqPerm l₁).symm_apply_apply] at hback
    exact hback.symm

/-! ### 2. Countable-Indexed Ordinal Concatenation (`BasicSeq.omegaConcat`) -/

private theorem ord_add_lt_add_left (a b c : Ordinal.{u}) : a + b < a + c ↔ b < c :=
  (Ordinal.isNormal_add_right a).strictMono.lt_iff_lt

private theorem ord_add_le_add_left (a b c : Ordinal.{u}) : a + b ≤ a + c ↔ b ≤ c :=
  (Ordinal.isNormal_add_right a).strictMono.le_iff_le

private theorem limitCellVal_eq_of_eventually_const {X : Type v} {l : Ordinal.{u}}
    (prev : ∀ ξ < l, Option X) {α : Ordinal.{u}} (hα : α < l) (v : Option X)
    (hconst : ∀ ξ (hξ : ξ < l), α ≤ ξ → prev ξ hξ = v) : limitCellVal l prev = v := by
  cases v with
  | some x => exact (limitCellVal_eq_some_iff l prev x).mpr ⟨α, hα, hconst⟩
  | none =>
    rw [limitCellVal_eq_none_iff]; intro x β hβ
    refine ⟨max α β, max_lt hα hβ, le_max_right _ _, ?_⟩
    rw [hconst (max α β) (max_lt hα hβ) (le_max_left α β)]; nofun

namespace BasicSeq

/-- Cumulative ordinal length of the first `n` stages of an `ℕ`-indexed sequence `seq`. -/
def prefixLen {p : Parity} {k : CubeKind} {L : Type u} (seq : ℕ → BasicSeq p k L) :
    ℕ → Ordinal.{u}
  | 0 => 0
  | n + 1 => prefixLen seq n + (seq n).len

@[simp] theorem prefixLen_zero {p : Parity} {k : CubeKind} {L : Type u}
    (seq : ℕ → BasicSeq p k L) : prefixLen seq 0 = 0 := by rfl

@[simp] theorem prefixLen_succ {p : Parity} {k : CubeKind} {L : Type u}
    (seq : ℕ → BasicSeq p k L) (n : ℕ) :
    prefixLen seq (n + 1) = prefixLen seq n + (seq n).len := by rfl

private theorem prefixLen_mono {p : Parity} {k : CubeKind} {L : Type u}
    (seq : ℕ → BasicSeq p k L) {n m : ℕ} (hnm : n ≤ m) :
    prefixLen seq n ≤ prefixLen seq m := by
  induction m with
  | zero => simp [Nat.le_zero.mp hnm]
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le hnm with hlt | rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans le_self_add
    · exact le_rfl

private noncomputable def prefixSeq {p : Parity} {k : CubeKind} {L : Type u}
    (seq : ℕ → BasicSeq p k L) : ℕ → BasicSeq p k L
  | 0 => BasicSeq.empty
  | n + 1 => (prefixSeq seq n).concat (seq n)

private theorem prefixSeq_len {p : Parity} {k : CubeKind} {L : Type u}
    (seq : ℕ → BasicSeq p k L) (n : ℕ) : (prefixSeq seq n).len = prefixLen seq n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prefixSeq, BasicSeq.concat_len, ih, prefixLen_succ]

/-- Stage-wise terminal labelling after executing the first `n` stages of `seq` on `f₀`. -/
noncomputable def stageTrace {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (seq : ℕ → BasicSeq p k L) (f₀ : Labelling p k L X) : ℕ → Labelling p k L X
  | 0 => f₀
  | n + 1 => (seq n).act (stageTrace seq f₀ n)

@[simp] theorem stageTrace_zero {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (seq : ℕ → BasicSeq p k L) (f₀ : Labelling p k L X) : stageTrace seq f₀ 0 = f₀ := by rfl

@[simp] theorem stageTrace_succ {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (seq : ℕ → BasicSeq p k L) (f₀ : Labelling p k L X) (n : ℕ) :
    stageTrace seq f₀ (n + 1) = (seq n).act (stageTrace seq f₀ n) := by rfl

private theorem prefixSeq_act {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (seq : ℕ → BasicSeq p k L) (f₀ : Labelling p k L X) (n : ℕ) :
    (prefixSeq seq n).act f₀ = stageTrace seq f₀ n := by
  induction n with
  | zero => rw [prefixSeq, BasicSeq.act_empty, stageTrace_zero]
  | succ n ih => rw [prefixSeq, BasicSeq.act_concat, ih, stageTrace_succ]

/-- Countable-indexed ordinal concatenation `seq 0 ⌢ seq 1 ⌢ ...` of length `⨆ n, prefixLen seq
n`. -/
noncomputable def omegaConcat {p : Parity} {k : CubeKind} {L : Type u}
    (seq : ℕ → BasicSeq p k L) : BasicSeq p k L where
  len := ⨆ n : ℕ, prefixLen seq n
  moves i := by
    classical
    have hEx : ∃ n : ℕ, i.1 < prefixLen seq n := Ordinal.lt_iSup_iff.mp i.2
    set m : ℕ := Nat.find hEx
    have hspec : i.1 < prefixLen seq m := Nat.find_spec hEx
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
      have hlt : i.1 < prefixLen seq 0 := hm0 ▸ hspec
      rw [prefixLen_zero] at hlt; exact not_lt_of_ge zero_le hlt
    have hm_prev : prefixLen seq (m - 1) ≤ i.1 :=
      not_lt.mp (Nat.find_min hEx (Nat.sub_lt hm_pos zero_lt_one))
    have hm_lt : i.1 - prefixLen seq (m - 1) < (seq (m - 1)).len := by
      refine (Ordinal.sub_lt_of_le hm_prev).mpr ?_
      rwa [← Nat.sub_add_cancel hm_pos, prefixLen_succ] at hspec
    exact (seq (m - 1)).moves ⟨i.1 - prefixLen seq (m - 1), hm_lt⟩

@[simp] theorem omegaConcat_len {p : Parity} {k : CubeKind} {L : Type u}
    (seq : ℕ → BasicSeq p k L) : (omegaConcat seq).len = ⨆ n : ℕ, prefixLen seq n := by rfl

private theorem moves_congr_idx {p : Parity} {k : CubeKind} {L : Type u}
    {seq : ℕ → BasicSeq p k L} {a b : ℕ} (hab : a = b) {x y : Ordinal.{u}} (hxy : x = y)
    (hx : x < (seq a).len) (hy : y < (seq b).len) :
    (seq a).moves ⟨x, hx⟩ = (seq b).moves ⟨y, hy⟩ := by subst hab; subst hxy; rfl

private theorem omegaConcat_moves_between {p : Parity} {k : CubeKind} {L : Type u}
    (seq : ℕ → BasicSeq p k L) {n : ℕ} {η : Ordinal.{u}}
    (hle : prefixLen seq n ≤ η) (hlt : η < prefixLen seq (n + 1)) :
    let hsup : η < (omegaConcat seq).len := Ordinal.lt_iSup_iff.mpr ⟨n + 1, hlt⟩
    let hsub : η - prefixLen seq n < (seq n).len :=
      (Ordinal.sub_lt_of_le hle).mpr (by simpa [prefixLen_succ] using hlt)
    (omegaConcat seq).moves ⟨η, hsup⟩ = (seq n).moves ⟨η - prefixLen seq n, hsub⟩ := by
  classical dsimp only [omegaConcat]
  have hEx : ∃ k : ℕ, η < prefixLen seq k := ⟨n + 1, hlt⟩
  have hfind : Nat.find hEx = n + 1 := (Nat.find_eq_iff hEx).mpr ⟨hlt, fun j hj hltj ↦
    not_lt_of_ge ((prefixLen_mono seq (Nat.lt_succ_iff.mp hj)).trans hle) hltj⟩
  exact moves_congr_idx (by omega) (by rw [hfind]; rfl) _ _

private theorem omegaConcat_moves_lt_prefixLen {p : Parity} {k : CubeKind} {L : Type u}
    (seq : ℕ → BasicSeq p k L) (n : ℕ) {η : Ordinal.{u}} (hη : η < prefixLen seq n)
    (hsup : η < (omegaConcat seq).len) (hpref : η < (prefixSeq seq n).len) :
    (omegaConcat seq).moves ⟨η, hsup⟩ = (prefixSeq seq n).moves ⟨η, hpref⟩ := by
  induction n with
  | zero => simp at hη
  | succ n ih =>
    by_cases hlt : η < prefixLen seq n
    · have hpref_n : η < (prefixSeq seq n).len := (prefixSeq_len seq n).symm ▸ hlt
      have hidx : (⟨η, hpref⟩ : Set.Iio (prefixSeq seq (n + 1)).len) =
          ⟨η, hpref_n.trans_le le_self_add⟩ := Subtype.ext rfl
      rw [ih hlt hpref_n, hidx, ← BasicSeq.concat_moves_left (prefixSeq seq n) (seq n) hpref_n]; rfl
    · have hle : prefixLen seq n ≤ η := not_lt.mp hlt
      rw [omegaConcat_moves_between seq hle hη]
      have hsub : η - prefixLen seq n < (seq n).len :=
        (Ordinal.sub_lt_of_le hle).mpr (by simpa [prefixLen_succ] using hη)
      have hidx : (⟨η, hpref⟩ : Set.Iio (prefixSeq seq (n + 1)).len) =
          ⟨(prefixSeq seq n).len + (η - prefixLen seq n),
            (ord_add_lt_add_left _ _ _).mpr hsub⟩ :=
        Subtype.ext (show η = (prefixSeq seq n).len + (η - prefixLen seq n) by
          rw [prefixSeq_len]; exact (Ordinal.add_sub_cancel_of_le hle).symm)
      rw [hidx]; exact (BasicSeq.concat_moves_right (prefixSeq seq n) (seq n) hsub).symm

/-- Trace of `omegaConcat seq` at stage `prefixLen seq n + ξ` (for `ξ ≤ (seq n).len`) matches
the trace of stage `n` starting from `stageTrace seq f₀ n`. -/
theorem omegaConcat_trace_prefixLen_add {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (seq : ℕ → BasicSeq p k L) (f₀ : Labelling p k L X) (n : ℕ) {ξ : Ordinal.{u}}
    (hξ : ξ ≤ (seq n).len) :
    (omegaConcat seq).trace f₀ (prefixLen seq n + ξ) =
      (seq n).trace (stageTrace seq f₀ n) ξ := by
  have h1 : prefixLen seq n + ξ ≤ (omegaConcat seq).len := by
    refine le_trans ((ord_add_le_add_left (prefixLen seq n) ξ (seq n).len).mpr hξ) ?_
    rw [← prefixLen_succ, omegaConcat_len]
    exact le_ciSup Ordinal.bddAbove_of_small (n + 1)
  have h2 : prefixLen seq n + ξ ≤ (prefixSeq seq (n + 1)).len := by
    rw [prefixSeq_len, prefixLen_succ]; exact (ord_add_le_add_left _ _ _).mpr hξ
  have hcongr := BasicSeq.trace_congr_prefix (s₁ := omegaConcat seq)
    (s₂ := prefixSeq seq (n + 1)) f₀ h1 h2
    (fun η hη ↦ omegaConcat_moves_lt_prefixLen seq (n + 1)
      (by simpa [prefixSeq_len] using hη.trans_le h2) _ _) _ le_rfl
  rw [hcongr, prefixSeq, ← prefixSeq_len seq n,
    BasicSeq.trace_concat_right (prefixSeq seq n) (seq n) f₀ hξ, prefixSeq_act]

/-- Trace of `omegaConcat seq` at boundary `prefixLen seq n` equals `stageTrace seq f₀ n`. -/
theorem omegaConcat_trace_prefixLen {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (seq : ℕ → BasicSeq p k L) (f₀ : Labelling p k L X) (n : ℕ) :
    (omegaConcat seq).trace f₀ (prefixLen seq n) = stageTrace seq f₀ n := by
  simpa using omegaConcat_trace_prefixLen_add seq f₀ n zero_le

/-- If every stage `seq n` has length `≤ B`, then `(omegaConcat seq).len ≤ B * ω`. -/
theorem omegaConcat_len_le {p : Parity} {k : CubeKind} {L : Type u}
    (seq : ℕ → BasicSeq p k L) {B : Ordinal.{u}} (hB : ∀ n, (seq n).len ≤ B) :
    (omegaConcat seq).len ≤ B * Ordinal.omega0 := by
  rw [omegaConcat_len, Ordinal.iSup_le_iff]; intro n
  have hpref : ∀ m, prefixLen seq m ≤ B * (m : Ordinal.{u}) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prefixLen_succ, Nat.cast_add_one, mul_add, mul_one]; exact add_le_add ih (hB m)
  exact (hpref n).trans (mul_le_mul' le_rfl (Ordinal.natCast_lt_omega0 n).le)

/-- **Pointwise stabilization for `omegaConcat`**: if cell `c` stabilizes from stage `N` onward
throughout every subsequent stage `n ≥ N`, then `(omegaConcat seq).act f₀ c = stageTrace seq f₀ N
c`. -/
theorem omegaConcat_act_of_stabilizes {p : Parity} {k : CubeKind} {L : Type u} {X : Type v}
    (seq : ℕ → BasicSeq p k L) (f₀ : Labelling p k L X) (c : Cell p k L) (N : ℕ)
    (hstab : ∀ n ≥ N, ∀ ξ ≤ (seq n).len,
      (seq n).trace (stageTrace seq f₀ n) ξ c = stageTrace seq f₀ N c) :
    (omegaConcat seq).act f₀ c = stageTrace seq f₀ N c := by
  rw [BasicSeq.act_def]
  by_cases hatt : ∃ n : ℕ, (omegaConcat seq).len = prefixLen seq n
  · obtain ⟨n, hn⟩ := hatt; let m := max N n
    have hm_le : prefixLen seq m ≤ (omegaConcat seq).len :=
      le_ciSup Ordinal.bddAbove_of_small m
    have hm_eq : (omegaConcat seq).len = prefixLen seq m :=
      le_antisymm (hn ▸ prefixLen_mono seq (le_max_right N n)) hm_le
    rw [hm_eq, omegaConcat_trace_prefixLen]
    simpa using hstab m (le_max_left N n) 0 zero_le
  · push Not at hatt
    have hlt_all : ∀ n : ℕ, prefixLen seq n < (omegaConcat seq).len := fun n ↦
      lt_of_le_of_ne (le_ciSup Ordinal.bddAbove_of_small n) (Ne.symm (hatt n))
    have hlim : Order.IsSuccLimit (omegaConcat seq).len := by
      refine Order.IsSuccLimit.mk (not_isMin_of_lt ((prefixLen_zero seq) ▸ hlt_all 0))
        (Order.isSuccPrelimit_of_succ_lt fun a ha ↦ ?_)
      obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.mp ((omegaConcat_len seq) ▸ ha)
      exact (Order.succ_le_of_lt hn).trans_lt (hlt_all n)
    rw [BasicSeq.trace_limit _ f₀ hlim c]
    refine limitCellVal_eq_of_eventually_const _ (hlt_all N) (stageTrace seq f₀ N c)
      fun ξ hξ hNξ ↦ ?_
    have hEx : ∃ k : ℕ, ξ < prefixLen seq k := Ordinal.lt_iSup_iff.mp ((omegaConcat_len seq) ▸ hξ)
    set m : ℕ := Nat.find hEx
    have hspec : ξ < prefixLen seq m := Nat.find_spec hEx
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
      have h0 : ξ < prefixLen seq 0 := hm0 ▸ hspec
      rw [prefixLen_zero] at h0; exact not_lt_of_ge zero_le h0
    have hm_prev : prefixLen seq (m - 1) ≤ ξ :=
      not_lt.mp (Nat.find_min hEx (Nat.sub_lt hm_pos zero_lt_one))
    have hm_sub : ξ - prefixLen seq (m - 1) < (seq (m - 1)).len := by
      refine (Ordinal.sub_lt_of_le hm_prev).mpr ?_
      rwa [← Nat.sub_add_cancel hm_pos, prefixLen_succ] at hspec
    have hN_le : N ≤ m - 1 := by
      by_contra hlt_N
      exact not_lt_of_ge ((prefixLen_mono seq (by omega : m ≤ N)).trans hNξ) hspec
    have hadd : ξ = prefixLen seq (m - 1) + (ξ - prefixLen seq (m - 1)) :=
      (Ordinal.add_sub_cancel_of_le hm_prev).symm
    rw [hadd, omegaConcat_trace_prefixLen_add seq f₀ (m - 1) hm_sub.le]
    exact hstab (m - 1) hN_le _ hm_sub.le

end BasicSeq

/-! ### 3. Countable Edgeless Target Algorithm (`lemma:std_access`) -/

private def layerEncode {p : Parity} {L : Type u} : Layer p L → Option (L ⊕ L)
  | .zero _ => none | .neg r => some (.inl r) | .pos r => some (.inr r)

private theorem countable_layer {p : Parity} {L : Type u} [Countable L] :
    Countable (Layer p L) :=
  Function.Injective.countable (f := layerEncode (p := p) (L := L)) fun a b h ↦ by
    cases a <;> cases b <;> simp_all [layerEncode]

private theorem ord_set_le_omega0 {p : Parity} {L : Type u} [Countable L] (S : Set (Layer p L)) :
    (#S).ord ≤ Ordinal.omega0.{u} := by
  have : Countable (Layer p L) := countable_layer
  have : Countable S := Subtype.countable
  exact (Cardinal.ord_le_ord.mpr (Cardinal.mk_le_aleph0_iff.mpr inferInstance)).trans_eq
    Cardinal.ord_aleph0

private noncomputable def altElems : List (alternatingGroup OctaRot) := by
  classical exact (Finset.univ : Finset (alternatingGroup OctaRot)).toList

private theorem altElems_nodup : altElems.Nodup := by classical exact Finset.nodup_toList _
private theorem mem_altElems (π : alternatingGroup OctaRot) : π ∈ altElems := by
  classical exact Finset.mem_toList.mpr (Finset.mem_univ π)
private theorem altElems_length_pos : 0 < altElems.length := by
  classical rw [altElems, Finset.length_toList]; exact Finset.card_pos.mpr ⟨1, Finset.mem_univ 1⟩

private noncomputable def foldClusterLoop {p : Parity} {L : Type u}
    (T_of : alternatingGroup OctaRot → ClusterMoveTemplate)
    (X_of Y_of : alternatingGroup OctaRot → Set (Layer p L))
    (l : List (alternatingGroup OctaRot)) : BasicSeq p .edgeless L :=
  l.foldl (fun acc π ↦ acc.concat (parallelClusterSeq (T_of π) (X_of π) (Y_of π))) BasicSeq.empty

private theorem foldClusterLoop_foldl_eq {p : Parity} {L : Type u}
    (s₀ : BasicSeq p .edgeless L) (T_of : alternatingGroup OctaRot → ClusterMoveTemplate)
    (X_of Y_of : alternatingGroup OctaRot → Set (Layer p L))
    (l : List (alternatingGroup OctaRot)) :
    l.foldl (fun acc π ↦ acc.concat (parallelClusterSeq (T_of π) (X_of π) (Y_of π))) s₀ =
      s₀.concat (foldClusterLoop T_of X_of Y_of l) := by
  induction l generalizing s₀ with
  | nil => simp [foldClusterLoop]
  | cons π πs ih =>
    change πs.foldl _ (s₀.concat (parallelClusterSeq (T_of π) (X_of π) (Y_of π))) =
      s₀.concat (πs.foldl _ (BasicSeq.empty.concat (parallelClusterSeq _ _ _)))
    rw [ih, BasicSeq.empty_concat, ih (s₀ := parallelClusterSeq (T_of π) (X_of π) (Y_of π)),
      BasicSeq.concat_assoc]

@[simp] private theorem foldClusterLoop_nil {p : Parity} {L : Type u}
    (T_of : alternatingGroup OctaRot → ClusterMoveTemplate)
    (X_of Y_of : alternatingGroup OctaRot → Set (Layer p L)) :
    foldClusterLoop T_of X_of Y_of [] = BasicSeq.empty := rfl

@[simp] private theorem foldClusterLoop_cons {p : Parity} {L : Type u}
    (T_of : alternatingGroup OctaRot → ClusterMoveTemplate)
    (X_of Y_of : alternatingGroup OctaRot → Set (Layer p L))
    (π : alternatingGroup OctaRot) (πs : List (alternatingGroup OctaRot)) :
    foldClusterLoop T_of X_of Y_of (π :: πs) =
      (parallelClusterSeq (T_of π) (X_of π) (Y_of π)).concat
        (foldClusterLoop T_of X_of Y_of πs) := by
  change πs.foldl _ (BasicSeq.empty.concat (parallelClusterSeq (T_of π) (X_of π) (Y_of π))) = _
  rw [BasicSeq.empty_concat, foldClusterLoop_foldl_eq]

@[simp] private theorem foldClusterLoop_append {p : Parity} {L : Type u}
    (T_of : alternatingGroup OctaRot → ClusterMoveTemplate)
    (X_of Y_of : alternatingGroup OctaRot → Set (Layer p L))
    (l₁ l₂ : List (alternatingGroup OctaRot)) :
    foldClusterLoop T_of X_of Y_of (l₁ ++ l₂) =
      (foldClusterLoop T_of X_of Y_of l₁).concat (foldClusterLoop T_of X_of Y_of l₂) := by
  induction l₁ with
  | nil => simp
  | cons _ _ ih => simp [ih, BasicSeq.concat_assoc]

private theorem isTwistFinite_foldClusterLoop {p : Parity} {L : Type u}
    (T_of : alternatingGroup OctaRot → ClusterMoveTemplate)
    (X_of Y_of : alternatingGroup OctaRot → Set (Layer p L))
    (l : List (alternatingGroup OctaRot)) :
    (foldClusterLoop T_of X_of Y_of l).IsTwistFinite := by
  induction l with
  | nil => exact BasicSeq.isTwistFinite_empty
  | cons _ _ ih =>
    rw [foldClusterLoop_cons]; exact (isTwistFinite_parallelClusterSeq _ _ _).concat ih

private theorem len_foldClusterLoop_le {p : Parity} {L : Type u}
    (T_of : alternatingGroup OctaRot → ClusterMoveTemplate)
    (X_of Y_of : alternatingGroup OctaRot → Set (Layer p L))
    (l : List (alternatingGroup OctaRot)) {B : Ordinal.{u}}
    (hB : ∀ π ∈ l, (parallelClusterSeq (T_of π) (X_of π) (Y_of π)).len ≤ B) :
    (foldClusterLoop T_of X_of Y_of l).len ≤ B * (l.length : Ordinal.{u}) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l' π ih =>
    rw [foldClusterLoop_append, foldClusterLoop_cons, foldClusterLoop_nil, BasicSeq.concat_empty,
      BasicSeq.concat_len, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one,
      mul_add, mul_one]
    exact add_le_add (ih fun π' hπ' ↦ hB π' (List.mem_append_left _ hπ'))
      (hB π (List.mem_append_right _ (List.mem_singleton_self _)))

private theorem moves_congr_seq {p : Parity} {k : CubeKind} {L : Type u}
    {s₁ s₂ : BasicSeq p k L} (h : s₁ = s₂) {P : BasicTwist p k L → Prop}
    (h₂ : ∀ i : Set.Iio s₂.len, P (s₂.moves i)) :
    ∀ i : Set.Iio s₁.len, P (s₁.moves i) := by subst h; exact h₂

private theorem moves_concat_prop {p : Parity} {k : CubeKind} {L : Type u}
    {s₁ s₂ : BasicSeq p k L} {P : BasicTwist p k L → Prop}
    (h₁ : ∀ i : Set.Iio s₁.len, P (s₁.moves i)) (h₂ : ∀ i : Set.Iio s₂.len, P (s₂.moves i)) :
    ∀ i : Set.Iio (s₁.concat s₂).len, P ((s₁.concat s₂).moves i) := by
  rintro ⟨η, hη⟩
  by_cases hlt : η < s₁.len
  · simpa [BasicSeq.concat_moves_left s₁ s₂ hlt] using h₁ ⟨η, hlt⟩
  · have hle : s₁.len ≤ η := not_lt.mp hlt
    have hξ : η - s₁.len < s₂.len :=
      (Ordinal.sub_lt_of_le hle).mpr (by simpa [BasicSeq.concat_len] using hη)
    have hj : (⟨s₁.len + (η - s₁.len),
        (ord_add_lt_add_left _ _ _).mpr hξ⟩ : Set.Iio (s₁.concat s₂).len) = ⟨η, hη⟩ :=
      Subtype.ext (Ordinal.add_sub_cancel_of_le hle)
    rw [← hj, BasicSeq.concat_moves_right s₁ s₂ hξ]; exact h₂ ⟨η - s₁.len, hξ⟩

private theorem moves_mem_ofList {p : Parity} {k : CubeKind} {L : Type u}
    (l : FinTwistSeq p k L) : ∀ j : Set.Iio (BasicSeq.ofList l).len,
    (BasicSeq.ofList l).moves j ∈ l := by
  induction l with
  | nil => rintro ⟨η, hη⟩; simp at hη
  | cons t ts ih =>
    exact moves_congr_seq (BasicSeq.ofList_cons t ts)
      (moves_concat_prop (fun _ ↦ List.mem_cons_self) (fun i ↦ List.mem_cons_of_mem _ (ih i)))

private theorem foldClusterLoop_moves_prop {p : Parity} {L : Type u}
    (T_of : alternatingGroup OctaRot → ClusterMoveTemplate)
    (X_of Y_of : alternatingGroup OctaRot → Set (Layer p L))
    (l : List (alternatingGroup OctaRot)) {P : BasicTwist p .edgeless L → Prop}
    (hP : ∀ π ∈ l, ∀ i : Set.Iio (parallelClusterSeq (T_of π) (X_of π) (Y_of π)).len,
      P ((parallelClusterSeq (T_of π) (X_of π) (Y_of π)).moves i)) :
    ∀ i : Set.Iio (foldClusterLoop T_of X_of Y_of l).len,
      P ((foldClusterLoop T_of X_of Y_of l).moves i) := by
  induction l with
  | nil => rintro ⟨η, hη⟩; simp at hη
  | cons π πs ih =>
    exact moves_congr_seq (foldClusterLoop_cons T_of X_of Y_of π πs)
      (moves_concat_prop (hP π List.mem_cons_self)
        (ih fun π' hπ' ↦ hP π' (List.mem_cons_of_mem _ hπ')))

private theorem foldClusterLoop_preserves_center {p : Parity} {L : Type u}
    (T_of : alternatingGroup OctaRot → ClusterMoveTemplate)
    (hsol : ∀ π : alternatingGroup OctaRot, IsClusterMovePermSolution.{u} (p := p) π.1 (T_of π))
    (X_of Y_of : alternatingGroup OctaRot → Set (Layer p L))
    (hX : ∀ π, ∀ x ∈ X_of π, x.IsPos) (hY : ∀ π, ∀ y ∈ Y_of π, y.IsNonneg)
    (hXY : ∀ π, Disjoint (X_of π) (Y_of π)) (l : List (alternatingGroup OctaRot))
    (g : Config p .edgeless L) {d : Cell p .edgeless L} (hd : d.IsCenter) :
    (foldClusterLoop T_of X_of Y_of l).act g d = g d := by
  induction l generalizing g with
  | nil => rw [foldClusterLoop_nil, BasicSeq.act_empty]
  | cons π πs ih =>
    rw [foldClusterLoop_cons, BasicSeq.act_concat, ih _]
    exact (parallelClusterSeq_act_of_permSol (hsol π) (hX π) (hY π) (hXY π) g).2.2 d hd

private theorem foldClusterLoop_preserves_outside {p : Parity} {L : Type u}
    (T_of : alternatingGroup OctaRot → ClusterMoveTemplate)
    (hsol : ∀ π : alternatingGroup OctaRot, IsClusterMovePermSolution.{u} (p := p) π.1 (T_of π))
    (X_of Y_of : alternatingGroup OctaRot → Set (Layer p L))
    (hX : ∀ π, ∀ x ∈ X_of π, x.IsPos) (hY : ∀ π, ∀ y ∈ Y_of π, y.IsNonneg)
    (hXY : ∀ π, Disjoint (X_of π) (Y_of π)) (l : List (alternatingGroup OctaRot))
    (g : Config p .edgeless L) {d : Cell p .edgeless L} (hd_nc : ¬ d.IsCenter)
    (hout : ∀ π ∈ l, ∀ c₀ ∈ clusterSet d, c₀.InFrontUpperRight →
      ∀ v w : Layer p L, c₀.coord .x = .inner v → c₀.coord .y = .inner w →
        (v, w) ∉ X_of π ×ˢ Y_of π ∪ X_of π ×ˢ X_of π ∪ Y_of π ×ˢ Y_of π) :
    (foldClusterLoop T_of X_of Y_of l).act g d = g d := by
  induction l generalizing g with
  | nil => rw [foldClusterLoop_nil, BasicSeq.act_empty]
  | cons π πs ih =>
    rw [foldClusterLoop_cons, BasicSeq.act_concat,
      ih _ fun π' hπ' ↦ hout π' (List.mem_cons_of_mem _ hπ')]
    exact (parallelClusterSeq_act_of_permSol (hsol π) (hX π) (hY π) (hXY π) g).2.1 d hd_nc
      (hout π List.mem_cons_self)

private theorem mem_clusterSet_mkFront_outside_iff {p : Parity} {L : Type u}
    {x y : Layer p L} (hx : x.IsPos) (hy : y.IsNonneg)
    {X Y : Set (Layer p L)} (hout : (x, y) ∉ X ×ˢ Y ∪ X ×ˢ X ∪ Y ×ˢ Y)
    {d : Cell p .edgeless L} (hd : d ∈ clusterSet (Cell.mkFront x y))
    {c₀ : Cell p .edgeless L} (hc₀_mem : c₀ ∈ clusterSet d) (hc₀_fur : c₀.InFrontUpperRight)
    {v w : Layer p L} (hv : c₀.coord .x = .inner v) (hw : c₀.coord .y = .inner w) :
    (v, w) ∉ X ×ˢ Y ∪ X ×ˢ X ∪ Y ×ˢ Y := by
  have hmk_fur := inFrontUpperRight_mkFront hx hy
  obtain ⟨_, _, huniq⟩ := existsUnique_inFrontUpperRight_clusterSet hmk_fur.2.2.2
  have hc₀_eq : c₀ = Cell.mkFront x y :=
    (huniq c₀ ⟨(clusterSet_eq_iff.mpr hd) ▸ hc₀_mem, hc₀_fur⟩).trans
      (huniq (Cell.mkFront x y) ⟨self_mem_clusterSet _, hmk_fur⟩).symm
  subst hc₀_eq; rwa [ExtCoord.inner.inj hv.symm, ExtCoord.inner.inj hw.symm]

private theorem not_mem_clusterSet_mkFront_of_ne {p : Parity} {L : Type u}
    {x₁ y₁ x₂ y₂ : Layer p L} (hx₁ : x₁.IsPos) (hy₁ : y₁.IsNonneg)
    (hx₂ : x₂.IsPos) (hy₂ : y₂.IsNonneg) (hne : x₁ ≠ x₂ ∨ y₁ ≠ y₂)
    {d : Cell p .edgeless L} (hd : d ∈ clusterSet (Cell.mkFront x₁ y₁)) :
    d ∉ clusterSet (Cell.mkFront x₂ y₂) := fun hmem ↦ by
  have hf₁ := inFrontUpperRight_mkFront hx₁ hy₁
  have hf₂ := inFrontUpperRight_mkFront hx₂ hy₂
  obtain ⟨_, _, huniq⟩ := existsUnique_inFrontUpperRight_clusterSet hf₁.2.2.2
  have hmem₁ : Cell.mkFront (p := p) (k := .edgeless) x₂ y₂ ∈ clusterSet (Cell.mkFront x₁ y₁) :=
    ((clusterSet_eq_iff.mpr hmem).symm.trans (clusterSet_eq_iff.mpr hd)) ▸ self_mem_clusterSet _
  have heq : Cell.mkFront (p := p) (k := .edgeless) x₁ y₁ = Cell.mkFront x₂ y₂ :=
    (huniq _ ⟨self_mem_clusterSet _, hf₁⟩).trans (huniq _ ⟨hmem₁, hf₂⟩).symm
  rcases hne with h | h
  · exact h (ExtCoord.inner.inj (congrArg (fun c ↦ c.coord .x) heq))
  · exact h (ExtCoord.inner.inj (congrArg (fun c ↦ c.coord .y) heq))

private theorem exists_mkFront_of_not_isCenter {p : Parity} {L : Type u}
    {d : Cell p .edgeless L} (hd : ¬ d.IsCenter) :
    ∃ (s : L) (w : Layer p L) (g : OctaRot),
      w.IsNonneg ∧ g • d = Cell.mkFront (.pos s) w ∧ d ∈ clusterSet (Cell.mkFront (.pos s) w) := by
  obtain ⟨c₀, ⟨hc₀_mem, hc₀_fur⟩, _⟩ := existsUnique_inFrontUpperRight_clusterSet hd
  have hc₀_def := (Cell.inFrontUpperRight_def c₀).mp hc₀_fur
  obtain ⟨v, hv⟩ := (ExtCoord.isInner_iff _).mp
    ((c₀.coord_edgeless_isInner_iff .x).mpr (by rw [hc₀_def.1]; decide))
  obtain ⟨w, hw⟩ := (ExtCoord.isInner_iff _).mp
    ((c₀.coord_edgeless_isInner_iff .y).mpr (by rw [hc₀_def.1]; decide))
  obtain ⟨s, rfl⟩ := (Layer.isPos_iff_exists v).mp ((ExtCoord.isPos_inner v).mp (hv ▸ hc₀_def.2.1))
  obtain ⟨g, hg⟩ := mem_clusterSet_iff.mp hc₀_mem
  have hc₀_eq : g • d = Cell.mkFront (.pos s) w := hg.symm ▸ eq_mkFront_of_coords hc₀_def.1 hv hw
  exact ⟨s, w, g, (ExtCoord.isNonneg_inner w).mp (hw ▸ hc₀_def.2.2.1), hc₀_eq,
    hc₀_eq ▸ (clusterSet_eq_iff.mpr (smul_mem_clusterSet g d)).symm ▸ self_mem_clusterSet d⟩

private theorem foldClusterLoop_solves {p : Parity} {L : Type u}
    (T_of : alternatingGroup OctaRot → ClusterMoveTemplate)
    (hsol : ∀ π : alternatingGroup OctaRot, IsClusterMovePermSolution.{u} (p := p) π.1 (T_of π))
    (X_of Y_of : alternatingGroup OctaRot → Set (Layer p L))
    (hX : ∀ π, ∀ x ∈ X_of π, x.IsPos) (hY : ∀ π, ∀ y ∈ Y_of π, y.IsNonneg)
    (hXY : ∀ π, Disjoint (X_of π) (Y_of π)) {l : List (alternatingGroup OctaRot)} (hl_nd : l.Nodup)
    (g f : Config p .edgeless L) {x y : Layer p L} (hx : x.IsPos) (hy : y.IsNonneg)
    {π₀ : alternatingGroup OctaRot} (hπ₀ : π₀ ∈ l) (hx₀ : x ∈ X_of π₀) (hy₀ : y ∈ Y_of π₀)
    (hout : ∀ π ∈ l, π ≠ π₀ → (x, y) ∉ X_of π ×ˢ Y_of π ∪ X_of π ×ˢ X_of π ∪ Y_of π ×ˢ Y_of π)
    (hmatch : ∀ q : OctaRot, g ((π₀.1⁻¹ q) • Cell.mkFront x y) = f (q • Cell.mkFront x y)) :
    ∀ d ∈ clusterSet (Cell.mkFront x y), (foldClusterLoop T_of X_of Y_of l).act g d = f d := by
  induction l generalizing g with
  | nil => cases hπ₀
  | cons π πs ih =>
    intro d hd
    have hnd' := List.nodup_cons.mp hl_nd
    rw [foldClusterLoop_cons, BasicSeq.act_concat]
    by_cases hπ : π = π₀
    · subst hπ
      have hd_nc : ¬ d.IsCenter := fun hc ↦ by
        obtain ⟨q, hq⟩ := mem_clusterSet_iff.mp hd
        exact not_isCenter_mkFront_of_isPos hx y ((OctaRot.isCenter_smul_iff q _).mp (hq ▸ hc))
      have hout_tail : ∀ π' ∈ πs, ∀ c₀ ∈ clusterSet d, c₀.InFrontUpperRight →
          ∀ v w : Layer p L, c₀.coord .x = .inner v → c₀.coord .y = .inner w →
            (v, w) ∉ X_of π' ×ˢ Y_of π' ∪ X_of π' ×ˢ X_of π' ∪ Y_of π' ×ˢ Y_of π' :=
        fun π' hπ' c₀ hc₀ hc₀_fur v w hv hw ↦ mem_clusterSet_mkFront_outside_iff hx hy
          (hout π' (List.mem_cons_of_mem _ hπ') (fun e ↦ hnd'.1 (e ▸ hπ'))) hd hc₀ hc₀_fur hv hw
      rw [foldClusterLoop_preserves_outside T_of hsol X_of Y_of hX hY hXY πs _ hd_nc hout_tail]
      obtain ⟨q, rfl⟩ := mem_clusterSet_iff.mp hd
      exact ((parallelClusterSeq_act_of_permSol (hsol π) (hX π) (hY π) (hXY π) g).1
        x hx₀ y hy₀ q).trans (hmatch q)
    · have hπ₀' : π₀ ∈ πs := (List.mem_cons.mp hπ₀).resolve_left (Ne.symm hπ)
      refine ih hnd'.2 _ hπ₀' (fun π' hπ' ↦ hout π' (List.mem_cons_of_mem _ hπ')) (fun q ↦ ?_) d hd
      have hmem : ((π₀.1⁻¹ q) : OctaRot) • Cell.mkFront (p := p) (k := .edgeless) x y ∈
          clusterSet (Cell.mkFront x y) := smul_mem_clusterSet _ _
      have hnc : ¬ ((π₀.1⁻¹ q) • Cell.mkFront x y).IsCenter :=
        mt (OctaRot.isCenter_smul_iff _ _).mp (not_isCenter_mkFront_of_isPos hx y)
      rw [(parallelClusterSeq_act_of_permSol (hsol π) (hX π) (hY π) (hXY π) g).2.1 _ hnc
        (fun c₀ hc₀ hc₀_fur v w hv hw ↦ mem_clusterSet_mkFront_outside_iff hx hy
          (hout π List.mem_cons_self hπ) hmem hc₀ hc₀_fur hv hw)]
      exact hmatch q

private theorem len_parallelClusterSeq_bound {p : Parity} {L : Type u} [Countable L]
    (T : ClusterMoveTemplate) (hT : T.length ≤ universalClusterSteps) (X Y : Set (Layer p L)) :
    (parallelClusterSeq (p := p) T X Y).len ≤
      Ordinal.omega0.{u} * ((3 * universalClusterSteps : ℕ) : Ordinal.{u}) := by
  have h1 : (1 : Ordinal.{u}) ≤ Ordinal.omega0.{u} := by
    simpa using (Ordinal.natCast_lt_omega0 1).le
  have hsum : (#X).ord + (#Y).ord + 1 ≤ Ordinal.omega0.{u} * ((3 : ℕ) : Ordinal.{u}) := by
    calc (#X).ord + (#Y).ord + 1
        ≤ Ordinal.omega0.{u} + Ordinal.omega0.{u} + Ordinal.omega0.{u} :=
          add_le_add (add_le_add (ord_set_le_omega0 X) (ord_set_le_omega0 Y)) h1
      _ = Ordinal.omega0.{u} * ((3 : ℕ) : Ordinal.{u}) := by
          rw [show (3 : ℕ) = 1 + 1 + 1 from rfl]
          simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  calc (parallelClusterSeq (p := p) T X Y).len
      ≤ ((#X).ord + (#Y).ord + 1) * (T.length : Ordinal.{u}) := len_parallelClusterSeq_le T X Y
    _ ≤ (Ordinal.omega0.{u} * ((3 : ℕ) : Ordinal.{u})) * (universalClusterSteps : Ordinal.{u}) :=
        mul_le_mul' hsum (Nat.cast_le.mpr hT)
    _ = Ordinal.omega0.{u} * ((3 * universalClusterSteps : ℕ) : Ordinal.{u}) := by
        rw [mul_assoc, ← Ordinal.natCast_mul]

private noncomputable def enumOfNonempty {L : Type u} [Countable L] (_ : Nonempty L) : ℕ → L :=
  (exists_surjective_nat L).choose

private theorem enumOfNonempty_surjective {L : Type u} [Countable L] (hL : Nonempty L) :
    Function.Surjective (enumOfNonempty hL) := (exists_surjective_nat L).choose_spec

private noncomputable def levelOf {L : Type u} [Countable L] (hL : Nonempty L) (r : L) : ℕ := by
  classical exact Nat.find (enumOfNonempty_surjective hL r)

private theorem enum_levelOf {L : Type u} [Countable L] (hL : Nonempty L) (r : L) :
    enumOfNonempty hL (levelOf hL r) = r := by
  classical exact Nat.find_spec (enumOfNonempty_surjective hL r)

private theorem levelOf_enum_le {L : Type u} [Countable L] (hL : Nonempty L) (n : ℕ) :
    levelOf hL (enumOfNonempty hL n) ≤ n := by
  classical exact Nat.find_min' (enumOfNonempty_surjective hL _) rfl

private theorem eq_enum_of_levelOf_eq {L : Type u} [Countable L] (hL : Nonempty L) {n : ℕ} {r : L}
    (hr : levelOf hL r = n) : r = enumOfNonempty hL n := (hr ▸ enum_levelOf hL r).symm

private def IsCoreCoord {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L) (N : ℕ)
    (x : ExtCoord p L) : Prop :=
  x.IsZero ∨ ∃ r : L, levelOf hL r < N ∧ (x = .inner (.pos r) ∨ x = .inner (.neg r))

private theorem isCoreCoord_actNeg_iff {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    (N : ℕ) (sg : Sign) (x : ExtCoord p L) :
    IsCoreCoord hL N (sg.actNeg x) ↔ IsCoreCoord hL N x := by
  cases sg with
  | pos => simp
  | neg =>
    simp only [Sign.actNeg_neg, IsCoreCoord, ExtCoord.isZero_neg_iff]
    refine or_congr_right (exists_congr fun _ ↦ and_congr_right fun _ ↦ ?_)
    constructor
    · rintro (h | h) <;> [right; left] <;> exact neg_eq_iff_eq_neg.mp h
    · rintro (h | h) <;> [right; left] <;> simp [h]

private def InCore {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L) (N : ℕ)
    (d : Cell p .edgeless L) : Prop :=
  ∀ i : Axis, i ≠ d.face.axis → IsCoreCoord hL N (d.coord i)

private theorem inCore_smul_iff {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L) (N : ℕ)
    (g : OctaRot) (d : Cell p .edgeless L) : InCore hL N (g • d) ↔ InCore hL N d := by
  refine ⟨fun hg i hi ↦ ?_, fun hd i hi ↦ ?_⟩
  · have hgi : g.perm i ≠ (g • d).face.axis := fun e ↦ by
      rw [OctaRot.smul_cell_face, OctaRot.actFace_axis] at e; exact hi (g.perm.injective e)
    have hc := hg (g.perm i) hgi
    rw [OctaRot.smul_cell_coord, OctaRot.actCoord_apply, Equiv.Perm.inv_def,
      g.perm.symm_apply_apply, isCoreCoord_actNeg_iff] at hc
    exact hc
  · have hgi : g.perm⁻¹ i ≠ d.face.axis := fun e ↦ hi (by
      rw [OctaRot.smul_cell_face, OctaRot.actFace_axis, ← e, Equiv.Perm.inv_def,
        g.perm.apply_symm_apply])
    rw [OctaRot.smul_cell_coord, OctaRot.actCoord_apply, isCoreCoord_actNeg_iff]
    exact hd (g.perm⁻¹ i) hgi

private theorem inCore_quarterTurn_inv_mem {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    (N : ℕ) (ax : Axis) (sg : Sign) {d : Cell p .edgeless L} (hd : InCore hL N d) :
    InCore hL N ((quarterTurn ax sg.toExtCoord)⁻¹ d) := by
  rw [quarterTurn_inv_eq_pow_three]
  by_cases hcoord : d.coord ax = sg.toExtCoord
  · rw [quarterTurn_pow_of_eq ax sg.toExtCoord 3 hcoord]
    change InCore hL N (rotCell ax (rotCell ax (rotCell ax d)))
    rw [← axisOctaRot_smul_cell, ← axisOctaRot_smul_cell, ← axisOctaRot_smul_cell,
      inCore_smul_iff, inCore_smul_iff, inCore_smul_iff]
    exact hd
  · rw [quarterTurn_pow_of_ne ax sg.toExtCoord 3 hcoord]; exact hd

private def InLayerBand {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L) (N : ℕ)
    (d : Cell p .edgeless L) : Prop :=
  d.IsCross ∨ ∃ i : Axis, i ≠ d.face.axis ∧
    ∃ r : L, levelOf hL r < N ∧ (d.coord i = .inner (.pos r) ∨ d.coord i = .inner (.neg r))

private theorem inLayerBand_of_inCore {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    (N : ℕ) {d : Cell p .edgeless L} (hd : InCore hL N d) : InLayerBand hL N d := by
  rcases hd d.face.axis.next (Axis.next_ne_self _) with hz | ⟨r, hr, heq⟩
  · exact Or.inl ⟨d.face.axis.next, hz⟩
  · exact Or.inr ⟨d.face.axis.next, Axis.next_ne_self _, r, hr, heq⟩

private theorem inLayerBand_smul_iff {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    (N : ℕ) (g : OctaRot) (d : Cell p .edgeless L) :
    InLayerBand hL N (g • d) ↔ InLayerBand hL N d := by
  have hsub : ∀ (h : OctaRot) (c : Cell p .edgeless L),
      InLayerBand hL N c → InLayerBand hL N (h • c) := by
    rintro h c (hc | ⟨i, hi, r, hr, heq⟩)
    · exact Or.inl ((OctaRot.isCross_smul_iff h c).mpr hc)
    · refine Or.inr ⟨h.perm i, fun e ↦ by
        rw [OctaRot.smul_cell_face, OctaRot.actFace_axis] at e; exact hi (h.perm.injective e),
        r, hr, ?_⟩
      rw [OctaRot.smul_cell_coord, OctaRot.actCoord_apply, Equiv.Perm.inv_def,
        h.perm.symm_apply_apply]
      cases h.flip (h.perm i) <;> rcases heq with heq | heq <;>
        [right; left; left; right] <;> simp [heq]
  exact ⟨fun hg ↦ by simpa using hsub g⁻¹ (g • d) hg, hsub g d⟩

private theorem exists_inCore_of_cell {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    (c : Cell p .edgeless L) : ∃ N : ℕ, InCore hL N c := by
  have idxBound : ∀ i : Axis, i ≠ c.face.axis → ∃ n : ℕ, IsCoreCoord hL n (c.coord i) := by
    intro i hi
    obtain ⟨a, ha⟩ := (ExtCoord.isInner_iff (c.coord i)).mp
      ((c.coord_edgeless_isInner_iff i).mpr hi)
    cases a with
    | zero h => exact ⟨0, Or.inl (by simp [ha])⟩
    | pos r => exact ⟨levelOf hL r + 1, Or.inr ⟨r, Nat.lt_succ_self _, Or.inl ha⟩⟩
    | neg r => exact ⟨levelOf hL r + 1, Or.inr ⟨r, Nat.lt_succ_self _, Or.inr ha⟩⟩
  obtain ⟨n1, hn1⟩ := idxBound c.face.axis.next (Axis.next_ne_self _)
  obtain ⟨n2, hn2⟩ := idxBound c.face.axis.prev (Axis.prev_ne_self _)
  have mono : ∀ {a b : ℕ} {x : ExtCoord p L}, a ≤ b → IsCoreCoord hL a x → IsCoreCoord hL b x := by
    rintro a b x hab (hz | ⟨r, hr, heq⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨r, lt_of_lt_of_le hr hab, heq⟩
  refine ⟨max n1 n2, fun i hi ↦ ?_⟩
  have hax : i = c.face.axis.next ∨ i = c.face.axis.prev := by
    cases h : c.face.axis <;> rw [h] at hi <;> cases i <;> simp_all
  rcases hax with rfl | rfl
  · exact mono (le_max_left _ _) hn1
  · exact mono (le_max_right _ _) hn2

private theorem permAct_quarterTurn_pow_of_fti {p : Parity} {L : Type u} {f : Config p .edgeless L}
    (hfti : f.IsFaceTwistInvariant) (ax : Axis) (sg : Sign) (n : ℕ) :
    permAct ((quarterTurn ax sg.toExtCoord) ^ n) f = f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, permAct_mul, (Labelling.isFaceTwistInvariant_def f).mp hfti ax sg, ih]

private theorem trace_preserves_inCore {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    {N : ℕ} {f g : Config p .edgeless L} (hf_leg : f.IsLegal) (hf_fti : f.IsFaceTwistInvariant)
    (hg_core : ∀ d : Cell p .edgeless L, InCore hL N d → g d = f d) (s : BasicSeq p .edgeless L)
    (hs_slices : ∀ i : Set.Iio s.len, (s.moves i).slice.IsExtreme ∨
      ∃ r : L, N ≤ levelOf hL r ∧
        ((s.moves i).slice = .inner (.pos r) ∨ (s.moves i).slice = .inner (.neg r))) :
    ∀ ξ ≤ s.len, ∀ d : Cell p .edgeless L, InCore hL N d → s.trace g ξ d = f d := by
  intro ξ
  refine Ordinal.limitRecOn ξ ?_ ?_ ?_
  · intro _ d hd; rw [s.trace_zero]; exact hg_core d hd
  · intro ζ ih hζ1 d hd
    have hζ : ζ < s.len := (Order.lt_succ ζ).trans_le (Order.succ_eq_add_one ζ ▸ hζ1)
    let t := s.moves ⟨ζ, hζ⟩
    rw [s.trace_add_one_of_lt g hζ, permAct_apply]
    rcases hs_slices ⟨ζ, hζ⟩ with hext | ⟨r, hr, hsl⟩
    · obtain ⟨sg, hsg⟩ := (ExtCoord.isExtreme_iff t.slice).mp hext
      have htp : t.toPerm = (quarterTurn t.axis sg.toExtCoord) ^ t.power.toNat := by
        rw [BasicTwist.toPerm_def, hsg]
      have hd_inv : InCore hL N (t.toPerm⁻¹ d) := by
        rw [htp, ← inv_pow]
        have hpow : ∀ m : ℕ, ∀ c : Cell p .edgeless L, InCore hL N c →
            InCore hL N (((quarterTurn (p := p) t.axis sg.toExtCoord)⁻¹ ^ m) c) := fun m ↦ by
          induction m with
          | zero => intro c hc; simpa using hc
          | succ m ihm =>
            intro c hc; rw [pow_succ, Equiv.Perm.mul_apply]
            exact ihm _ (inCore_quarterTurn_inv_mem hL N t.axis sg hc)
        exact hpow t.power.toNat d hd
      rw [ih hζ.le (t.toPerm⁻¹ d) hd_inv, ← permAct_apply t.toPerm f d, htp,
        permAct_quarterTurn_pow_of_fti hf_fti]
    · have hne : d.coord t.axis ≠ t.slice := fun h ↦ by
        by_cases hax : t.axis = d.face.axis
        · rw [hax] at h; have hnot := d.coord_face_not_isInner
          rcases hsl with hsl | hsl <;> rw [h, hsl] at hnot <;>
            exact absurd (ExtCoord.isInner_inner _) hnot
        · rcases hd t.axis hax with hz | ⟨r', hr', h'⟩
          · rcases hsl with hsl | hsl <;> rw [h, hsl] at hz <;> simp at hz
          · rw [h] at h'
            rcases hsl with hsl | hsl <;> rcases h' with h' | h' <;> rw [hsl] at h' <;>
              first
              | (cases h'; done)
              | exact absurd (Layer.pos_injective (ExtCoord.inner.inj h')) (by rintro rfl; omega)
              | exact absurd (Layer.neg_injective (ExtCoord.inner.inj h')) (by rintro rfl; omega)
      rw [perm_inv_eq (t.toPerm_apply_of_ne hne), ih hζ.le d hd]
  · intro l hl ih hl_le d hd
    obtain ⟨col, hcol⟩ := Option.ne_none_iff_exists'.mp ((Labelling.isLegal_def f).mp hf_leg d)
    rw [s.trace_limit g hl d, hcol, limitCellVal_eq_some_iff]
    exact ⟨0, hl.bot_lt, fun ζ hζ _ ↦ (ih ζ hζ (hζ.le.trans hl_le) d hd).trans hcol⟩

private noncomputable def chooseTemplate {p : Parity} (π : alternatingGroup OctaRot) :
    ClusterMoveTemplate :=
  (exists_clusterMovePerm_of_alternating.{u} (p := p) π.1 π.2).choose

private theorem chooseTemplate_len {p : Parity} (π : alternatingGroup OctaRot) :
    (chooseTemplate.{u} (p := p) π).length ≤ universalClusterSteps :=
  (exists_clusterMovePerm_of_alternating.{u} (p := p) π.1 π.2).choose_spec.1

private theorem chooseTemplate_sol {p : Parity} (π : alternatingGroup OctaRot) :
    IsClusterMovePermSolution.{u} (p := p) π.1 (chooseTemplate.{u} (p := p) π) :=
  (exists_clusterMovePerm_of_alternating.{u} (p := p) π.1 π.2).choose_spec.2

private noncomputable def matchAlt {p : Parity} {L : Type u} (g f : Config p .edgeless L)
    (c : Cell p .edgeless L) : alternatingGroup OctaRot := by
  classical
  exact if h : (clusterPatternOf g c).HasFourPerColor ∧ (clusterPatternOf f c).HasFourPerColor
    then ⟨(exists_alternating_of_hasFourPerColor_pair h.1 h.2).choose,
      (exists_alternating_of_hasFourPerColor_pair h.1 h.2).choose_spec.1⟩
    else 1

private theorem matchAlt_spec {p : Parity} {L : Type u} {g f : Config p .edgeless L}
    (hg : g.IsLegal) (hf : f.IsLegal) {c : Cell p .edgeless L}
    (h4g : (clusterPatternOf g c).HasFourPerColor)
    (h4f : (clusterPatternOf f c).HasFourPerColor) (q : OctaRot) :
    g (((matchAlt g f c).1⁻¹ q) • c) = f (q • c) := by
  classical
  have h : (clusterPatternOf g c).HasFourPerColor ∧ (clusterPatternOf f c).HasFourPerColor :=
    ⟨h4g, h4f⟩
  have hpat := (exists_alternating_of_hasFourPerColor_pair h.1 h.2).choose_spec.2 q
  have hval : (matchAlt g f c).1 = (exists_alternating_of_hasFourPerColor_pair h.1 h.2).choose := by
    simp [matchAlt, h]
  rw [hval, eq_some_clusterPatternOf_of_isLegal hg c, hpat,
    ← eq_some_clusterPatternOf_of_isLegal hf c]

private noncomputable def stageZeroSeq {p : Parity} {L : Type u}
    (g f : Config p .edgeless L) : BasicSeq p .edgeless L := by
  classical
  cases p with
  | even => exact BasicSeq.empty
  | odd =>
    let lc : FinTwistSeq .odd .edgeless L :=
      if h : g.IsStandard ∧ f.IsStandard
        then (exists_finSeq_align_center_target h.1 h.2).choose else []
    let gc := (BasicSeq.ofList lc).act g
    let X₀ : alternatingGroup OctaRot → Set (Layer .odd L) := fun π ↦
      {x : Layer .odd L | ∃ s : L, x = .pos s ∧ matchAlt gc f (Cell.mkFront (.pos s) 0) = π}
    exact (BasicSeq.ofList lc).concat (foldClusterLoop (chooseTemplate.{u} (p := .odd)) X₀
      (fun _ ↦ {0}) altElems)

private noncomputable def stageSuccPartA {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    (n : ℕ) (g f : Config p .edgeless L) : BasicSeq p .edgeless L :=
  let xn : Layer p L := .pos (enumOfNonempty hL n)
  let Xa : alternatingGroup OctaRot → Set (Layer p L) := fun π ↦
    {x : Layer p L | ∃ s : L, n < levelOf hL s ∧ x = .pos s ∧
      matchAlt g f (Cell.mkFront (.pos s) xn) = π}
  foldClusterLoop (chooseTemplate.{u} (p := p)) Xa (fun _ ↦ {xn}) altElems

private noncomputable def stageSuccPartB {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    (n : ℕ) (g₁ f : Config p .edgeless L) : BasicSeq p .edgeless L :=
  let xn : Layer p L := .pos (enumOfNonempty hL n)
  let Yb : alternatingGroup OctaRot → Set (Layer p L) := fun π ↦
    {y : Layer p L | ∃ s : L, n < levelOf hL s ∧ y = .pos s ∧
      matchAlt g₁ f (Cell.mkFront xn (.pos s)) = π}
  foldClusterLoop (chooseTemplate.{u} (p := p)) (fun _ ↦ {xn}) Yb altElems

private noncomputable def stageSuccPartC {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    (n : ℕ) (g₂ f : Config p .edgeless L) : BasicSeq p .edgeless L := by
  classical
  let xn : Layer p L := .pos (enumOfNonempty hL n)
  let cdiag : Cell p .edgeless L := Cell.mkFront xn xn
  let ldiag : FinTwistSeq p .edgeless L :=
    if h : g₂.IsLegal ∧ f.IsLegal ∧ (clusterPatternOf g₂ cdiag).HasFourPerColor ∧
        (clusterPatternOf f cdiag).HasFourPerColor
      then (exists_finSeq_cluster_target h.1 h.2.1 (self_mem_clusterSet cdiag)
        (inFrontUpperRight_mkFront (of_eq_true (Layer.isPos_pos _)) (Layer.isNonneg_pos _))
        rfl rfl h.2.2.1 h.2.2.2).choose
      else []
  exact BasicSeq.ofList ldiag

private noncomputable def stageSuccSeq {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    (n : ℕ) (g f : Config p .edgeless L) : BasicSeq p .edgeless L := by
  classical
  exact if levelOf hL (enumOfNonempty hL n) < n then BasicSeq.empty else
    let sa := stageSuccPartA hL n g f; let sb := stageSuccPartB hL n (sa.act g) f
    (sa.concat sb).concat (stageSuccPartC hL n (sb.act (sa.act g)) f)

private noncomputable def buildState {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    (f₀ f : Config p .edgeless L) : ℕ → Config p .edgeless L
  | 0 => f₀
  | 1 => (stageZeroSeq f₀ f).act f₀
  | n + 2 => (stageSuccSeq hL n (buildState hL f₀ f (n + 1)) f).act
      (buildState hL f₀ f (n + 1))

private noncomputable def buildSeq {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    (f₀ f : Config p .edgeless L) : ℕ → BasicSeq p .edgeless L
  | 0 => stageZeroSeq f₀ f
  | n + 1 => stageSuccSeq hL n (buildState hL f₀ f (n + 1)) f

private theorem stageTrace_buildSeq {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    (f₀ f : Config p .edgeless L) (n : ℕ) :
    BasicSeq.stageTrace (buildSeq hL f₀ f) f₀ n = buildState hL f₀ f n := by
  induction n with
  | zero => rfl
  | succ n ih => cases n with | zero => rfl | succ k => rw [BasicSeq.stageTrace_succ, ih]; rfl

private theorem isTwistFinite_stageZeroSeq {p : Parity} {L : Type u}
    (g f : Config p .edgeless L) : (stageZeroSeq g f).IsTwistFinite := by
  classical cases p with
  | even => exact BasicSeq.isTwistFinite_empty
  | odd => exact (BasicSeq.isTwistFinite_ofList _).concat (isTwistFinite_foldClusterLoop _ _ _ _)

private theorem isTwistFinite_stageSuccSeq {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    (n : ℕ) (g f : Config p .edgeless L) : (stageSuccSeq hL n g f).IsTwistFinite := by
  classical dsimp only [stageSuccSeq]; split_ifs
  · exact BasicSeq.isTwistFinite_empty
  · exact ((isTwistFinite_foldClusterLoop _ _ _ _).concat
      (isTwistFinite_foldClusterLoop _ _ _ _)).concat (BasicSeq.isTwistFinite_ofList _)

private theorem buildState_isStandard {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    {f₀ f : Config p .edgeless L} (hf₀ : f₀.IsStandard) (n : ℕ) :
    (buildState hL f₀ f n).IsStandard := by
  induction n with
  | zero => exact hf₀
  | succ n ih =>
    cases n with
    | zero =>
      exact Labelling.IsStandard.preserved_of_isConvergentOver hf₀
        ((isTwistFinite_stageZeroSeq f₀ f).isUniversallyConvergent.isConvergentOver
          ((Labelling.isStandard_def f₀).mp hf₀).1)
    | succ k =>
      exact Labelling.IsStandard.preserved_of_isConvergentOver ih
        ((isTwistFinite_stageSuccSeq hL k _ f).isUniversallyConvergent.isConvergentOver
          ((Labelling.isStandard_def _).mp ih).1)

private theorem len_buildSeq_le {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    (f₀ f : Config p .edgeless L) :
    let C := 1 + 2 * (3 * universalClusterSteps * altElems.length)
    ∀ n, (buildSeq hL f₀ f n).len ≤ Ordinal.omega0.{u} * (C : Ordinal.{u}) := by
  intro C n
  let K := 3 * universalClusterSteps * altElems.length
  have hlist_le : ∀ l : FinTwistSeq p .edgeless L,
      (BasicSeq.ofList l).len ≤ Ordinal.omega0.{u} * ((1 : ℕ) : Ordinal.{u}) := fun l ↦ by
    rw [BasicSeq.ofList_len]; simpa using (Ordinal.natCast_lt_omega0 l.length).le
  have hloop_le : ∀ (X_of Y_of : alternatingGroup OctaRot → Set (Layer p L)),
      (foldClusterLoop (chooseTemplate.{u} (p := p)) X_of Y_of altElems).len ≤
        Ordinal.omega0.{u} * (K : Ordinal.{u}) := fun X_of Y_of ↦ by
    refine (len_foldClusterLoop_le _ _ _ altElems fun π _ ↦
      len_parallelClusterSeq_bound (chooseTemplate π) (chooseTemplate_len π) _ _).trans ?_
    rw [mul_assoc, ← Ordinal.natCast_mul]
  cases n with
  | zero =>
    dsimp only [buildSeq, stageZeroSeq]
    classical cases p with
    | even => simp
    | odd =>
      rw [BasicSeq.concat_len]
      refine (add_le_add (hlist_le _) (hloop_le _ _)).trans ?_
      rw [← mul_add, ← Nat.cast_add]; exact mul_le_mul' le_rfl (Nat.cast_le.mpr (by omega))
  | succ m =>
    dsimp only [buildSeq, stageSuccSeq]
    classical split_ifs
    · simp
    · rw [BasicSeq.concat_len, BasicSeq.concat_len]
      refine (add_le_add (add_le_add (hloop_le _ _) (hloop_le _ _)) (hlist_le _)).trans ?_
      rw [← mul_add, ← mul_add, ← Nat.cast_add, ← Nat.cast_add]
      exact mul_le_mul' le_rfl (Nat.cast_le.mpr (by omega))

private theorem stageSuccSeq_slices {p : Parity} {L : Type u} [Countable L] (hL : Nonempty L)
    {n N : ℕ} (hNn : N ≤ n) (g f : Config p .edgeless L) :
    ∀ i : Set.Iio (stageSuccSeq hL n g f).len,
      ((stageSuccSeq hL n g f).moves i).slice.IsExtreme ∨
      ∃ r : L, N ≤ levelOf hL r ∧
        (((stageSuccSeq hL n g f).moves i).slice = .inner (.pos r) ∨
          ((stageSuccSeq hL n g f).moves i).slice = .inner (.neg r)) := by
  classical
  let P : BasicTwist p .edgeless L → Prop := fun t ↦ t.slice.IsExtreme ∨
    ∃ r : L, N ≤ levelOf hL r ∧ (t.slice = .inner (.pos r) ∨ t.slice = .inner (.neg r))
  change ∀ i : Set.Iio (stageSuccSeq hL n g f).len, P ((stageSuccSeq hL n g f).moves i)
  by_cases hlt : levelOf hL (enumOfNonempty hL n) < n
  · have heq : stageSuccSeq hL n g f = BasicSeq.empty := by
      dsimp only [stageSuccSeq]; split_ifs; rfl
    exact moves_congr_seq (P := P) heq fun ⟨η, hη⟩ ↦ by simp at hη
  · have hlevel_n : levelOf hL (enumOfNonempty hL n) = n :=
      le_antisymm (levelOf_enum_le hL n) (not_lt.mp hlt)
    let g₁ := (stageSuccPartA hL n g f).act g
    let g₂ := (stageSuccPartB hL n g₁ f).act g₁
    have ha : ∀ i : Set.Iio (stageSuccPartA hL n g f).len,
        P ((stageSuccPartA hL n g f).moves i) := by
      refine foldClusterLoop_moves_prop _ _ _ altElems fun π _ i ↦ ?_
      rcases parallelClusterSeq_slices _ _ _ i with hext | ⟨z, hz, hsl⟩
      · exact Or.inl hext
      · rcases hz with ⟨s, hs, rfl, _⟩ | rfl
        · exact Or.inr ⟨s, hNn.trans hs.le, by simpa using hsl⟩
        · exact Or.inr ⟨enumOfNonempty hL n, hNn.trans_eq hlevel_n.symm, by simpa using hsl⟩
    have hb : ∀ i : Set.Iio (stageSuccPartB hL n g₁ f).len,
        P ((stageSuccPartB hL n g₁ f).moves i) := by
      refine foldClusterLoop_moves_prop _ _ _ altElems fun π _ i ↦ ?_
      rcases parallelClusterSeq_slices _ _ _ i with hext | ⟨z, hz, hsl⟩
      · exact Or.inl hext
      · rcases hz with rfl | ⟨s, hs, rfl, _⟩
        · exact Or.inr ⟨enumOfNonempty hL n, hNn.trans_eq hlevel_n.symm, by simpa using hsl⟩
        · exact Or.inr ⟨s, hNn.trans hs.le, by simpa using hsl⟩
    have hc : ∀ i : Set.Iio (stageSuccPartC hL n g₂ f).len,
        P ((stageSuccPartC hL n g₂ f).moves i) := by
      dsimp only [stageSuccPartC]; intro i; have hm := moves_mem_ofList _ i
      split_ifs at hm with hcd
      · have hsl := (exists_finSeq_cluster_target hcd.1 hcd.2.1 (self_mem_clusterSet _)
          (inFrontUpperRight_mkFront (of_eq_true (Layer.isPos_pos _)) (Layer.isNonneg_pos _))
          rfl rfl hcd.2.2.1 hcd.2.2.2).choose_spec.1 _ hm
        rcases hsl with hext | h | h | h | h <;>
          first
          | exact Or.inl hext
          | exact Or.inr ⟨_, hNn.trans_eq hlevel_n.symm, Or.inl h⟩
          | exact Or.inr ⟨_, hNn.trans_eq hlevel_n.symm, Or.inr (by simpa using h)⟩
      · simp at hm
    have heq : stageSuccSeq hL n g f =
        ((stageSuccPartA hL n g f).concat (stageSuccPartB hL n g₁ f)).concat
          (stageSuccPartC hL n g₂ f) := by dsimp only [stageSuccSeq]; split_ifs; rfl
    exact moves_congr_seq (P := P) heq (moves_concat_prop (moves_concat_prop ha hb) hc)

private theorem buildState_one_inLayerBand_zero {p : Parity} {L : Type u} [Countable L]
    (hL : Nonempty L) {f₀ f : Config p .edgeless L} (hf₀ : f₀.IsStandard) (hf : f.IsStandard) :
    ∀ d : Cell p .edgeless L, InLayerBand hL 0 d → buildState hL f₀ f 1 d = f d := by
  intro d hd
  have hcross : d.IsCross := by
    rcases hd with hc | ⟨_, _, _, hr, _⟩
    · exact hc
    · exact absurd hr (Nat.not_lt_zero _)
  cases p with
  | even => exact absurd hcross (Cell.not_isCross_even d)
  | odd =>
    dsimp only [buildState, stageZeroSeq]
    classical
    let lc := (exists_finSeq_align_center_target hf₀ hf).choose
    have hlc_eq : (if h : f₀.IsStandard ∧ f.IsStandard
        then (exists_finSeq_align_center_target h.1 h.2).choose else []) = lc := by
      split_ifs with h' <;> [rfl; exact absurd ⟨hf₀, hf⟩ h']
    rw [hlc_eq, BasicSeq.act_concat]; let gc := (BasicSeq.ofList lc).act f₀
    have hgc_std : gc.IsStandard := Labelling.IsStandard.preserved_of_isConvergentOver hf₀
      ((BasicSeq.isTwistFinite_ofList lc).isUniversallyConvergent.isConvergentOver
        ((Labelling.isStandard_def f₀).mp hf₀).1)
    have hgc_leg : gc.IsLegal := ((Labelling.isStandard_def gc).mp hgc_std).1
    have hf_leg : f.IsLegal := ((Labelling.isStandard_def f).mp hf).1
    let X₀ : alternatingGroup OctaRot → Set (Layer .odd L) := fun π ↦
      {x : Layer .odd L | ∃ s : L, x = .pos s ∧ matchAlt gc f (Cell.mkFront (.pos s) 0) = π}
    let Y₀ : alternatingGroup OctaRot → Set (Layer .odd L) := fun _ ↦ {0}
    have hX : ∀ π, ∀ x ∈ X₀ π, x.IsPos := fun _ _ ⟨s, hs, _⟩ ↦
      hs ▸ of_eq_true (Layer.isPos_pos s)
    have hY : ∀ π, ∀ y ∈ Y₀ π, y.IsNonneg := fun _ _ hy ↦
      (show _ = (0 : Layer .odd L) from hy) ▸ Layer.isNonneg_zero rfl
    have hXY : ∀ π, Disjoint (X₀ π) (Y₀ π) := fun π ↦ Set.disjoint_right.mpr fun y hy ⟨s, hs, _⟩ ↦
      by rw [show y = 0 from hy] at hs; cases hs
    by_cases hc : d.IsCenter
    · rw [foldClusterLoop_preserves_center _ chooseTemplate_sol X₀ Y₀ hX hY hXY altElems gc hc]
      exact (exists_finSeq_align_center_target hf₀ hf).choose_spec.2 d hc
    · obtain ⟨s, w, g_oct, _, hc₀_eq, hd_mem⟩ := exists_mkFront_of_not_isCenter hc
      have hw_zero : w.IsZero := by
        obtain ⟨j, hj⟩ := (OctaRot.isCross_smul_iff g_oct d).mpr hcross
        rw [hc₀_eq] at hj
        cases j with
        | x => rw [Cell.mkFront_coord_x, ExtCoord.isZero_inner] at hj
               exact absurd hj (Layer.not_isZero_pos s)
        | y => rw [Cell.mkFront_coord_y, ExtCoord.isZero_inner] at hj; exact hj
        | z => rw [Cell.mkFront_coord_z] at hj; exact absurd hj ExtCoord.not_isZero_posInf
      have hw0 : w = 0 := by
        have h0 := (ExtCoord.isZero_odd_iff (.inner w)).mp ((ExtCoord.isZero_inner w).mpr hw_zero)
        rw [ExtCoord.zero_odd_def] at h0; exact ExtCoord.inner.inj h0
      rw [hw0] at hd_mem
      let π₀ := matchAlt gc f (Cell.mkFront (.pos s) 0)
      have hout : ∀ π ∈ altElems, π ≠ π₀ → (Layer.pos s, (0 : Layer .odd L)) ∉
          X₀ π ×ˢ Y₀ π ∪ X₀ π ×ˢ X₀ π ∪ Y₀ π ×ˢ Y₀ π := by
        intro π _ hne hmem
        rcases hmem with (⟨⟨s', hs', heq⟩, _⟩ | ⟨_, ⟨s', hs', _⟩⟩) | ⟨hs0, _⟩
        · rcases Layer.pos_injective hs' with rfl; exact hne heq.symm
        · cases hs'
        · cases hs0
      have h4g := ((Labelling.isStandard_def gc).mp hgc_std).2.1 (Cell.mkFront (.pos s) 0)
        (not_isCenter_mkFront_of_isPos (of_eq_true (Layer.isPos_pos s)) 0)
      have h4f := ((Labelling.isStandard_def f).mp hf).2.1 (Cell.mkFront (.pos s) 0)
        (not_isCenter_mkFront_of_isPos (of_eq_true (Layer.isPos_pos s)) 0)
      exact foldClusterLoop_solves _ chooseTemplate_sol X₀ Y₀ hX hY hXY altElems_nodup gc f
        (of_eq_true (Layer.isPos_pos s)) (Layer.isNonneg_zero rfl) (mem_altElems π₀) ⟨s, rfl, rfl⟩
        rfl hout (matchAlt_spec hgc_leg hf_leg h4g h4f) d hd_mem

private theorem buildState_succ_inLayerBand {p : Parity} {L : Type u} [Countable L]
    (hL : Nonempty L) {f₀ f : Config p .edgeless L} (hf₀ : f₀.IsStandard)
    (hf : f.IsStandard) (N : ℕ) :
    ∀ d : Cell p .edgeless L, InLayerBand hL N d → buildState hL f₀ f (N + 1) d = f d := by
  induction N with
  | zero => exact buildState_one_inLayerBand_zero hL hf₀ hf
  | succ N ih =>
    intro d hd
    change (stageSuccSeq hL N (buildState hL f₀ f (N + 1)) f).act
      (buildState hL f₀ f (N + 1)) d = f d
    set g := buildState hL f₀ f (N + 1); set r := enumOfNonempty hL N
    have hg_std := buildState_isStandard hL (f := f) hf₀ (N + 1)
    have hg_leg := ((Labelling.isStandard_def g).mp hg_std).1
    have hf_leg := ((Labelling.isStandard_def f).mp hf).1
    classical dsimp only [stageSuccSeq]
    split_ifs with hlt
    · rw [BasicSeq.act_empty]; refine ih d ?_
      rcases hd with hc | ⟨i, hi, s, hs, heq⟩
      · exact Or.inl hc
      · refine Or.inr ⟨i, hi, s, ?_, heq⟩
        by_contra hge
        have hlt' : levelOf hL r < N := hlt
        have hsr : s = r := eq_enum_of_levelOf_eq hL (by omega)
        subst hsr; exact hge hlt'
    · have hlevel_r : levelOf hL r = N := le_antisymm (levelOf_enum_le hL N) (not_lt.mp hlt)
      set xn : Layer p L := .pos r
      set sa := stageSuccPartA hL N g f; set g₁ := sa.act g
      set sb := stageSuccPartB hL N g₁ f; set g₂ := sb.act g₁
      set sc := stageSuccPartC hL N g₂ f
      have hg₁_std : g₁.IsStandard := Labelling.IsStandard.preserved_of_isConvergentOver hg_std
        ((isTwistFinite_foldClusterLoop _ _ _ _).isUniversallyConvergent.isConvergentOver hg_leg)
      have hg₁_leg := ((Labelling.isStandard_def g₁).mp hg₁_std).1
      have hg₂_std : g₂.IsStandard := Labelling.IsStandard.preserved_of_isConvergentOver hg₁_std
        ((isTwistFinite_foldClusterLoop _ _ _ _).isUniversallyConvergent.isConvergentOver hg₁_leg)
      have hg₂_leg := ((Labelling.isStandard_def g₂).mp hg₂_std).1
      let Xa : alternatingGroup OctaRot → Set (Layer p L) := fun π ↦
        {x : Layer p L | ∃ s : L, N < levelOf hL s ∧ x = .pos s ∧
          matchAlt g f (Cell.mkFront (.pos s) xn) = π}
      let Yb : alternatingGroup OctaRot → Set (Layer p L) := fun π ↦
        {y : Layer p L | ∃ s : L, N < levelOf hL s ∧ y = .pos s ∧
          matchAlt g₁ f (Cell.mkFront xn (.pos s)) = π}
      have hXa_pos : ∀ π, ∀ x ∈ Xa π, x.IsPos := fun _ _ ⟨s, _, hs, _⟩ ↦
        hs ▸ of_eq_true (Layer.isPos_pos s)
      have hYb_nn : ∀ π, ∀ y ∈ Yb π, y.IsNonneg := fun _ _ ⟨s, _, hs, _⟩ ↦
        hs ▸ Layer.isNonneg_pos s
      have hxn_pos : xn.IsPos := of_eq_true (Layer.isPos_pos r)
      have hxn_nn : xn.IsNonneg := Layer.isNonneg_pos r
      have hXYa : ∀ π, Disjoint (Xa π) ({xn} : Set (Layer p L)) := fun π ↦
        Set.disjoint_right.mpr fun y hy ⟨s, hs, hys, _⟩ ↦ by
          rcases Layer.pos_injective (hys.symm.trans hy) with rfl; omega
      have hXYb : ∀ π, Disjoint ({xn} : Set (Layer p L)) (Yb π) := fun π ↦
        Set.disjoint_left.mpr fun x hx ⟨s, hs, hxs, _⟩ ↦ by
          rcases Layer.pos_injective (hx.symm.trans hxs) with rfl; omega
      have h4std : ∀ (h : Config p .edgeless L), h.IsStandard → ∀ (a b : Layer p L), a.IsPos →
          (clusterPatternOf h (Cell.mkFront a b)).HasFourPerColor := fun h hs a b ha ↦
        ((Labelling.isStandard_def h).mp hs).2.1 _ (not_isCenter_mkFront_of_isPos ha b)
      have h4g₂ := h4std g₂ hg₂_std xn xn hxn_pos
      have h4f_diag := h4std f hf xn xn hxn_pos
      have hsc_spec := (exists_finSeq_cluster_target hg₂_leg hf_leg (self_mem_clusterSet _)
        (inFrontUpperRight_mkFront hxn_pos hxn_nn) rfl rfl h4g₂ h4f_diag).choose_spec
      have hsc_act : (∀ w ∈ clusterSet (Cell.mkFront xn xn), sc.act g₂ w = f w) ∧
          (∀ w ∉ clusterSet (Cell.mkFront xn xn), sc.act g₂ w = g₂ w) := by
        dsimp only [sc, stageSuccPartC]; split_ifs with h'
        · exact hsc_spec.2
        · exact absurd ⟨hg₂_leg, hf_leg, h4g₂, h4f_diag⟩ h'
      obtain ⟨hsc_diag, hsc_out⟩ := hsc_act
      rw [BasicSeq.act_concat, BasicSeq.act_concat]; change sc.act g₂ d = f d
      by_cases hc : d.IsCenter
      · rw [hsc_out d fun hmem ↦ by
          obtain ⟨q, hq⟩ := mem_clusterSet_iff.mp hmem
          exact not_isCenter_mkFront_of_isPos hxn_pos xn
            ((OctaRot.isCenter_smul_iff q _).mp (hq ▸ hc))]
        change (foldClusterLoop _ (fun _ ↦ {xn}) Yb altElems).act g₁ d = f d
        rw [foldClusterLoop_preserves_center _ chooseTemplate_sol (fun _ ↦ {xn}) Yb
          (fun _ _ hx ↦ hx ▸ hxn_pos) hYb_nn hXYb altElems g₁ hc]
        change (foldClusterLoop _ Xa (fun _ ↦ {xn}) altElems).act g d = f d
        rw [foldClusterLoop_preserves_center _ chooseTemplate_sol Xa (fun _ ↦ {xn}) hXa_pos
          (fun _ _ hy ↦ hy ▸ hxn_nn) hXYa altElems g hc]
        exact ih d (Or.inl hc.isCross)
      · obtain ⟨s₁, w, g_oct, hw_nn, hc₀_eq, hd_mem⟩ := exists_mkFront_of_not_isCenter hc
        have hc₀_band : InLayerBand hL (N + 1) (Cell.mkFront (.pos s₁) w) :=
          (hc₀_eq ▸ (inLayerBand_smul_iff hL (N + 1) g_oct d)).mpr hd
        by_cases hbandN : InLayerBand hL N d
        · have hc₀_bandN : InLayerBand hL N (Cell.mkFront (.pos s₁) w) :=
            (hc₀_eq ▸ (inLayerBand_smul_iff hL N g_oct d)).mpr hbandN
          have hor_out : w.IsZero ∨ levelOf hL s₁ < N ∨
              ∃ s₂ : L, w = .pos s₂ ∧ levelOf hL s₂ < N := by
            rcases hc₀_bandN with ⟨j, hj⟩ | ⟨j, hj, s, hs, heq⟩
            · cases j with | x | z => simp at hj | y => left; simpa using hj
            · cases j with
              | x => rcases heq with heq | heq
                     · exact Or.inr (Or.inl (Layer.pos_injective (ExtCoord.inner.inj heq) ▸ hs))
                     · cases heq
              | y => rcases heq with heq | heq
                     · exact Or.inr (Or.inr ⟨s, ExtCoord.inner.inj heq, hs⟩)
                     · exfalso; have hg_nn := (Layer.isNonneg_def w).mp hw_nn
                       rw [ExtCoord.inner.inj heq, Layer.grade_neg_layer] at hg_nn; omega
              | z => simp at hj
          let S : Set (Layer p L) := {z | z = xn ∨ ∃ s : L, N < levelOf hL s ∧ z = .pos s}
          have hS_not : Layer.pos s₁ ∉ S ∨ w ∉ S := by
            have hnotS : ∀ z ∈ S, ¬ z.IsZero ∧ ∀ s : L, z = .pos s → N ≤ levelOf hL s := by
              rintro z (rfl | ⟨s, hs, rfl⟩)
              · exact ⟨Layer.not_isZero_pos r, fun s hs ↦
                  by rw [Layer.pos_injective hs] at hlevel_r; exact hlevel_r.ge⟩
              · exact ⟨Layer.not_isZero_pos s, fun s' hs' ↦
                  by rw [Layer.pos_injective hs'] at hs; exact hs.le⟩
            rcases hor_out with hw0 | hs₁ | ⟨s₂, hs₂, hs₂l⟩
            · exact Or.inr fun hmem ↦ (hnotS w hmem).1 hw0
            · exact Or.inl fun hmem ↦ absurd hs₁ (not_lt_of_ge ((hnotS _ hmem).2 s₁ rfl))
            · exact Or.inr fun hmem ↦ absurd hs₂l (not_lt_of_ge ((hnotS _ hmem).2 s₂ hs₂))
          have hout_sub : ∀ {X Y : Set (Layer p L)}, X ⊆ S → Y ⊆ S →
              (.pos s₁, w) ∉ X ×ˢ Y ∪ X ×ˢ X ∪ Y ×ˢ Y := fun {X Y} hX hY hmem ↦ by
            rcases hS_not with h | h <;> rcases hmem with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩ <;>
              first | exact h (hX h1) | exact h (hX h2) | exact h (hY h1) | exact h (hY h2)
          have hdiag_out : d ∉ clusterSet (Cell.mkFront xn xn) :=
            not_mem_clusterSet_mkFront_of_ne (of_eq_true (Layer.isPos_pos s₁)) hw_nn
              hxn_pos hxn_nn (by
                rcases hS_not with h | h <;> [left; right] <;> exact fun e ↦ h (e ▸ Or.inl rfl))
              hd_mem
          have hpres : ∀ (X Y : alternatingGroup OctaRot → Set (Layer p L))
              (hX' : ∀ π, ∀ x ∈ X π, x.IsPos) (hY' : ∀ π, ∀ y ∈ Y π, y.IsNonneg)
              (hXY' : ∀ π, Disjoint (X π) (Y π)) (g' : Config p .edgeless L),
              (∀ π ∈ altElems, X π ⊆ S ∧ Y π ⊆ S) →
              (foldClusterLoop (chooseTemplate.{u} (p := p)) X Y altElems).act g' d = g' d :=
            fun X Y hX' hY' hXY' g' hsub ↦ foldClusterLoop_preserves_outside _ chooseTemplate_sol
              X Y hX' hY' hXY' altElems g' hc fun π hπ c' hc' hc'_fur v' w' hv' hw' ↦
                mem_clusterSet_mkFront_outside_iff (of_eq_true (Layer.isPos_pos s₁)) hw_nn
                  (hout_sub (hsub π hπ).1 (hsub π hπ).2) hd_mem hc' hc'_fur hv' hw'
          rw [hsc_out d hdiag_out]
          change (foldClusterLoop _ (fun _ ↦ {xn}) Yb altElems).act g₁ d = f d
          rw [hpres (fun _ ↦ {xn}) Yb (fun _ _ hx ↦ hx ▸ hxn_pos) hYb_nn hXYb g₁
            fun _ _ ↦ ⟨fun _ hz ↦ Or.inl hz, fun _ ⟨s, hs, hys, _⟩ ↦ Or.inr ⟨s, hs, hys⟩⟩]
          change (foldClusterLoop _ Xa (fun _ ↦ {xn}) altElems).act g d = f d
          rw [hpres Xa (fun _ ↦ {xn}) hXa_pos (fun _ _ hy ↦ hy ▸ hxn_nn) hXYa g
            fun _ _ ↦ ⟨fun _ ⟨s, hs, hxs, _⟩ ↦ Or.inr ⟨s, hs, hxs⟩, fun _ hz ↦ Or.inl hz⟩]
          exact ih d hbandN
        · have hc₀_not_bandN : ¬ InLayerBand hL N (Cell.mkFront (.pos s₁) w) := by
            rwa [← hc₀_eq, inLayerBand_smul_iff]
          have hw_nz : ¬ w.IsZero := fun hw0 ↦ hc₀_not_bandN (Or.inl ⟨.y, by simpa using hw0⟩)
          have hw_pos : w.IsPos := (Layer.isPos_def w).mpr <| by
            have := (Layer.isNonneg_def w).mp hw_nn
            have := mt (Layer.isZero_def w).mpr hw_nz; have := w.grade_bounds; omega
          obtain ⟨s₂, rfl⟩ := (Layer.isPos_iff_exists w).mp hw_pos
          have hs₁_ge : N ≤ levelOf hL s₁ := by
            by_contra hltN
            exact hc₀_not_bandN (Or.inr ⟨.x, by simp, s₁, not_le.mp hltN, Or.inl rfl⟩)
          have hs₂_ge : N ≤ levelOf hL s₂ := by
            by_contra hltN
            exact hc₀_not_bandN (Or.inr ⟨.y, by simp, s₂, not_le.mp hltN, Or.inl rfl⟩)
          have hs_or : s₁ = r ∨ s₂ = r := by
            rcases hc₀_band with hcr | ⟨j, hj, s, hs, heq⟩
            · exact absurd (Or.inl hcr) hc₀_not_bandN
            · cases j with
              | x => rcases heq with heq | heq
                     · rcases Layer.pos_injective (ExtCoord.inner.inj heq) with rfl
                       exact Or.inl (eq_enum_of_levelOf_eq hL (by omega))
                     · cases heq
              | y => rcases heq with heq | heq
                     · rcases Layer.pos_injective (ExtCoord.inner.inj heq) with rfl
                       exact Or.inr (eq_enum_of_levelOf_eq hL (by omega))
                     · cases heq
              | z => simp at hj
          by_cases hs₁r : s₁ = r
          · subst hs₁r
            by_cases hs₂r : s₂ = r
            · subst hs₂r; exact hsc_diag d (by simpa [xn] using hd_mem)
            · have hs₂_gt : N < levelOf hL s₂ :=
                lt_of_le_of_ne hs₂_ge fun e ↦ hs₂r (eq_enum_of_levelOf_eq hL e.symm)
              rw [hsc_out d (not_mem_clusterSet_mkFront_of_ne (of_eq_true (Layer.isPos_pos r))
                (Layer.isNonneg_pos s₂) hxn_pos hxn_nn
                (Or.inr fun e ↦ hs₂r (Layer.pos_injective e)) hd_mem)]
              let π₀ := matchAlt g₁ f (Cell.mkFront xn (.pos s₂))
              have hout_b : ∀ π ∈ altElems, π ≠ π₀ → (xn, Layer.pos s₂) ∉
                  ({xn} : Set (Layer p L)) ×ˢ Yb π ∪ ({xn} : Set (Layer p L)) ×ˢ {xn} ∪
                    Yb π ×ˢ Yb π := by
                intro π _ hne hmem
                rcases hmem with (⟨_, ⟨s', _, hs', heq⟩⟩ | ⟨_, hs₂⟩) | ⟨⟨s', hs', heq, _⟩, _⟩
                · rcases Layer.pos_injective hs' with rfl; exact hne heq.symm
                · exact hs₂r (Layer.pos_injective hs₂)
                · rcases Layer.pos_injective heq with rfl; omega
              exact foldClusterLoop_solves _ chooseTemplate_sol (fun _ ↦ {xn}) Yb
                (fun _ _ hx ↦ hx ▸ hxn_pos) hYb_nn hXYb altElems_nodup g₁ f hxn_pos
                (Layer.isNonneg_pos s₂) (mem_altElems π₀) rfl ⟨s₂, hs₂_gt, rfl, rfl⟩ hout_b
                (matchAlt_spec hg₁_leg hf_leg (h4std g₁ hg₁_std _ _ hxn_pos)
                  (h4std f hf _ _ hxn_pos)) d (by simpa [xn] using hd_mem)
          · have hs₂r : s₂ = r := hs_or.resolve_left hs₁r; subst hs₂r
            have hs₁_gt : N < levelOf hL s₁ :=
              lt_of_le_of_ne hs₁_ge fun e ↦ hs₁r (eq_enum_of_levelOf_eq hL e.symm)
            rw [hsc_out d (not_mem_clusterSet_mkFront_of_ne (of_eq_true (Layer.isPos_pos s₁))
              (Layer.isNonneg_pos r) hxn_pos hxn_nn
              (Or.inl fun e ↦ hs₁r (Layer.pos_injective e)) hd_mem)]
            have hout_b : ∀ π ∈ altElems, (Layer.pos s₁, xn) ∉
                ({xn} : Set (Layer p L)) ×ˢ Yb π ∪ ({xn} : Set (Layer p L)) ×ˢ {xn} ∪
                  Yb π ×ˢ Yb π := by
              intro π _ hmem
              rcases hmem with (⟨hx, _⟩ | ⟨hx, _⟩) | ⟨_, ⟨s', hs', heq, _⟩⟩
              · exact hs₁r (Layer.pos_injective hx)
              · exact hs₁r (Layer.pos_injective hx)
              · rcases Layer.pos_injective heq with rfl; omega
            change (foldClusterLoop _ (fun _ ↦ {xn}) Yb altElems).act g₁ d = f d
            rw [foldClusterLoop_preserves_outside _ chooseTemplate_sol (fun _ ↦ {xn}) Yb
              (fun _ _ hx ↦ hx ▸ hxn_pos) hYb_nn hXYb altElems g₁ hc
              (fun π hπ c' hc' hc'_fur v' w' hv' hw' ↦ mem_clusterSet_mkFront_outside_iff
                (of_eq_true (Layer.isPos_pos s₁)) (Layer.isNonneg_pos r) (hout_b π hπ)
                hd_mem hc' hc'_fur hv' hw')]
            let π₀ := matchAlt g f (Cell.mkFront (.pos s₁) xn)
            have hout_a : ∀ π ∈ altElems, π ≠ π₀ → (Layer.pos s₁, xn) ∉
                Xa π ×ˢ ({xn} : Set (Layer p L)) ∪ Xa π ×ˢ Xa π ∪
                  ({xn} : Set (Layer p L)) ×ˢ {xn} := by
              intro π _ hne hmem
              rcases hmem with (⟨⟨s', _, hs', heq⟩, _⟩ | ⟨_, ⟨s', hs', heq, _⟩⟩) | ⟨hx, _⟩
              · rcases Layer.pos_injective hs' with rfl; exact hne heq.symm
              · rcases Layer.pos_injective heq with rfl; omega
              · exact hs₁r (Layer.pos_injective hx)
            have hs₁_pos : (Layer.pos (p := p) s₁).IsPos := of_eq_true (Layer.isPos_pos s₁)
            exact foldClusterLoop_solves _ chooseTemplate_sol Xa (fun _ ↦ {xn}) hXa_pos
              (fun _ _ hy ↦ hy ▸ hxn_nn) hXYa altElems_nodup g f hs₁_pos
              (Layer.isNonneg_pos r) (mem_altElems π₀) ⟨s₁, hs₁_gt, rfl, rfl⟩ rfl hout_a
              (matchAlt_spec hg_leg hf_leg (h4std g hg_std _ _ hs₁_pos)
                (h4std f hf _ _ hs₁_pos)) d (by simpa [xn] using hd_mem)

/-- **Lemma 18** (`lemma:std_access`, `arXiv:2502.01650v1`, Section 5, lines 703–714): on a
countable edgeless cube `Cell p .edgeless L`, every standard face-twist-invariant configuration `f`
is accessible from any standard configuration `f₀` in at most $\omega^2$ moves. -/
theorem lemma_std_access {p : Parity} {L : Type u} [Countable L]
    {f₀ f : Config p .edgeless L} (hf₀ : f₀.IsStandard) (hf : f.IsStandard)
    (hfti : f.IsFaceTwistInvariant) : IsAccessibleIn f₀ f (Ordinal.omega0 ^ 2) := by
  have hom_le_sq : Ordinal.omega0.{u} ≤ Ordinal.omega0.{u} ^ 2 :=
    (mul_one _).symm.trans_le ((mul_le_mul' le_rfl (by
      simpa using (Ordinal.natCast_lt_omega0 1).le)).trans_eq (pow_two _).symm)
  rw [isAccessibleIn_def]
  by_cases hne : Nonempty L
  · let seq := buildSeq hne f₀ f
    let C := 1 + 2 * (3 * universalClusterSteps * altElems.length)
    have hC_pos : 0 < C := by have := altElems_length_pos; omega
    have hlen : (BasicSeq.omegaConcat seq).len ≤ Ordinal.omega0.{u} ^ 2 := by
      refine (BasicSeq.omegaConcat_len_le seq (len_buildSeq_le hne f₀ f)).trans_eq ?_
      rw [mul_assoc, Ordinal.natCast_mul_omega0 hC_pos, pow_two]
    have hact : (BasicSeq.omegaConcat seq).act f₀ = f := by
      ext c; obtain ⟨N, hcN⟩ := exists_inCore_of_cell hne c
      have hval : BasicSeq.stageTrace seq f₀ (N + 1) c = f c := by
        rw [stageTrace_buildSeq]
        exact buildState_succ_inLayerBand hne hf₀ hf N c (inLayerBand_of_inCore hne N hcN)
      have hf_leg : f.IsLegal := ((Labelling.isStandard_def f).mp hf).1
      have hstep : ∀ k ≥ N, (∀ d, InCore hne N d → buildState hne f₀ f (k + 1) d = f d) →
          ∀ ξ ≤ (seq (k + 1)).len, ∀ d, InCore hne N d →
            (seq (k + 1)).trace (BasicSeq.stageTrace seq f₀ (k + 1)) ξ d = f d := by
        intro k hk ihcore ξ hξ d hd; rw [stageTrace_buildSeq]
        exact trace_preserves_inCore hne hf_leg hfti ihcore _
          (stageSuccSeq_slices hne (p := p) (N := N) hk _ f) ξ hξ d hd
      have hcore_all : ∀ m ≥ N + 1, ∀ d, InCore hne N d →
          buildState hne f₀ f m d = f d := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base => exact fun d hd ↦
            buildState_succ_inLayerBand hne hf₀ hf N d (inLayerBand_of_inCore hne N hd)
        | succ k hk ih =>
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          intro d hd; change (seq (k' + 1)).act (buildState hne f₀ f (k' + 1)) d = f d
          rw [← stageTrace_buildSeq hne f₀ f (k' + 1), BasicSeq.act_def]
          exact hstep k' (by omega) ih _ le_rfl d hd
      rw [BasicSeq.omegaConcat_act_of_stabilizes seq f₀ c (N + 1) (fun m hm ξ hξ ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
        exact (hstep k (by omega) (hcore_all _ hm) ξ hξ c hcN).trans hval.symm), hval]
    exact ⟨BasicSeq.omegaConcat seq, hlen, hact⟩
  · have hEmpty : IsEmpty L := not_nonempty_iff.mp hne
    cases p with
    | even =>
      have hempty_cell : IsEmpty (Cell .even .edgeless L) := ⟨fun c ↦ by
        obtain ⟨a, _⟩ := (ExtCoord.isInner_iff _).mp
          ((c.coord_edgeless_isInner_iff c.face.axis.next).mpr (Axis.next_ne_self _))
        cases a with | neg r | pos r => exact hEmpty.false r | zero h => cases h⟩
      exact ⟨BasicSeq.empty, zero_le, funext fun c ↦ (hempty_cell.false c).elim⟩
    | odd =>
      have hcenter_all : ∀ c : Cell .odd .edgeless L, c.IsCenter := fun c i hi ↦ by
        obtain ⟨a, ha⟩ := (ExtCoord.isInner_iff _).mp ((c.coord_edgeless_isInner_iff i).mpr hi)
        cases a with
        | neg r | pos r => exact (hEmpty.false r).elim
        | zero h => rw [ha, ExtCoord.isZero_inner]; exact of_eq_true (Layer.isZero_zero h)
      obtain ⟨l, _, hl⟩ := exists_finSeq_align_center_target hf₀ hf
      refine ⟨BasicSeq.ofList l, ?_, funext fun c ↦ hl c (hcenter_all c)⟩
      rw [BasicSeq.ofList_len]; exact (Ordinal.natCast_lt_omega0 l.length).le.trans hom_le_sq

/-! ### 4. Theorem 16 (`thm:edgeless_countable_solution`) and Corollary 17 (`cor:GN_edgeless`) -/

/-- **Theorem 16** (`thm:edgeless_countable_solution`, `arXiv:2502.01650v1`, Section 5, lines
582–585): on a countable edgeless cube `Cell p .edgeless L`, every legal accessible
configuration `f` is solvable in at most $\omega^2$ moves
(`IsAccessibleIn f fSolved (Ordinal.omega0 ^ 2)` and `∃ θ ≤ Ordinal.omega0 ^ 2, IsSolvableIn f θ`).
-/
theorem thm_edgeless_countable_solution {p : Parity} {L : Type u} [Countable L]
    {f : Config p .edgeless L} (hacc : IsAccessible f) (hleg : f.IsLegal) :
    IsAccessibleIn f fSolved (Ordinal.omega0 ^ 2) ∧
      ∃ θ ≤ Ordinal.omega0 ^ 2, IsSolvableIn f θ := by
  have hacc_in : IsAccessibleIn f fSolved (Ordinal.omega0 ^ 2) :=
    lemma_std_access (IsAccessible.isStandard hacc hleg) isStandard_fSolved
      isFaceTwistInvariant_fSolved
  obtain ⟨s, hs_len, hs_act⟩ := (isAccessibleIn_def f fSolved (Ordinal.omega0 ^ 2)).mp hacc_in
  exact ⟨hacc_in, s.len, hs_len, ⟨s, rfl, hs_act⟩⟩

/-- Specialization of **Theorem 16** to `#L = Cardinal.aleph0`. -/
theorem thm_edgeless_aleph0_solution {p : Parity} {L : Type u} (hL : #L = Cardinal.aleph0)
    {f : Config p .edgeless L} (hacc : IsAccessible f) (hleg : f.IsLegal) :
    IsAccessibleIn f fSolved (Ordinal.omega0 ^ 2) ∧
      ∃ θ ≤ Ordinal.omega0 ^ 2, IsSolvableIn f θ :=
  have : Countable L := Cardinal.mk_le_aleph0_iff.mp hL.le
  thm_edgeless_countable_solution hacc hleg

/-- **Corollary 17** (`cor:GN_edgeless`, `arXiv:2502.01650v1`, Section 5, lines 692–695): for any
countable `L`, shortest solve lengths of legal accessible configurations on `Cell p .edgeless L` are
bounded above and God's number is at most $\omega^2$. -/
theorem cor_edgeless_godsNumber (p : Parity) (L : Type u) [Countable L] :
    BddAbove (shortestSolveLen '' {f : Config p .edgeless L | IsAccessible f ∧ f.IsLegal}) ∧
      godsNumber p .edgeless L ≤ Ordinal.omega0 ^ 2 := by
  refine godsNumber_le_of_forall_le fun f ha hl ↦ ?_
  obtain ⟨_, θ, hθ, hsolv⟩ := thm_edgeless_countable_solution ha hl
  exact (shortestSolveLen_le hsolv).trans hθ

/-- Specialization of **Corollary 17** to the countable odd edgeless cube `EdgelessCube L` with
`#L = Cardinal.aleph0`. -/
theorem cor_edgelessCube_godsNumber {L : Type u} (hL : #L = Cardinal.aleph0) :
    BddAbove (shortestSolveLen '' {f : Config .odd .edgeless L | IsAccessible f ∧ f.IsLegal}) ∧
      godsNumber .odd .edgeless L ≤ Ordinal.omega0 ^ 2 :=
  have : Countable L := Cardinal.mk_le_aleph0_iff.mp hL.le
  cor_edgeless_godsNumber .odd L

end Papers.arxiv_2502_01650
