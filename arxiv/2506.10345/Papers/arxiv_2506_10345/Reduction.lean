module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Bär, Moe T. Wynn, Sander J. J.
   Leemans, "Technical Report with Proofs for A Full Picture in Conformance Checking:
   Efficiently Summarizing All Optimal Alignments", arXiv:2506.10345 (v1),
   https://arxiv.org/abs/2506.10345v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10345.SkipAlignments

/-!
# Reduction Rules, Termination, Local Confluence, and Canonicity (Propositions 1 & 2)

This module formalizes the reduction rules `(R1)–(R3)`, the strict tree-preorder `BlockLt` on block
addresses, Proposition 1, Proposition 2, and
Newman's Lemma canonicity from Section 4.4 of `arXiv:2506.10345v1` under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2506_10345.BlockLt`, `Papers.arxiv_2506_10345.blockLt_iff_lcaAddr_prefix`,
  `Papers.arxiv_2506_10345.areParallel_trans_of_blockLt`:
  strict tree pre-order on block addresses and transitivity of `AreParallel` across `BlockLt`.
* `Papers.arxiv_2506_10345.ReductionStep`,
  `Papers.arxiv_2506_10345.ReductionStep.isSkipAlignment`:
  reduction rules `(R1)–(R3)` on skip alignments and preservation of `IsSkipAlignment`.
* `Papers.arxiv_2506_10345.t1Count`, `Papers.arxiv_2506_10345.t2Count`,
  `Papers.arxiv_2506_10345.reductionWeight`,
  `Papers.arxiv_2506_10345.ReductionStep.reductionWeight_lt`,
  `Papers.arxiv_2506_10345.isTerminating_reductionStep`:
  weighting function $(|\delta| + 1) \cdot |t_1| + |t_2|$ and Proposition 1.
* `Papers.arxiv_2506_10345.isLocallyConfluent_reductionStep`,
  `Papers.arxiv_2506_10345.isConfluent_reductionStep`,
  `Papers.arxiv_2506_10345.isChurchRosser_reductionStep`,
  `Papers.arxiv_2506_10345.reductionNormalForm_unique`,
  `Papers.arxiv_2506_10345.existsUnique_reductionNormalForm`:
  Proposition 2 and canonicity via Newman's Lemma.

## Source correspondence
* `sections/proofs.tex`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2506_10345

variable {A : Type*}

/-! ### 1. Strict Tree Pre-Order on Blocks (`BlockLt`) and LCA Parallel Transitivity -/

/-- Strict lexicographic tree pre-order `BlockLt p₁ p₂` on block addresses `BlockAddr = List Bool`.
Using a tree-consistent pre-order ensures parallel transitivity (`areParallel_trans_of_blockLt`),
which is required for `(R3, R3)` local confluence. -/
def BlockLt (p₁ p₂ : BlockAddr) : Prop := List.Lex (· < ·) p₁ p₂

/-- Definitional expansion of `BlockLt`. -/
theorem blockLt_def (p₁ p₂ : BlockAddr) : BlockLt p₁ p₂ = List.Lex (· < ·) p₁ p₂ := rfl

/-- Characterization of `BlockLt` via `List.Lex (· < ·)`. -/
@[simp, grind =] theorem blockLt_iff {p₁ p₂ : BlockAddr} :
    BlockLt p₁ p₂ ↔ List.Lex (· < ·) p₁ p₂ := Iff.rfl

/-- Decidability of `BlockLt`. -/
instance instDecidableRelBlockLt : DecidableRel BlockLt :=
  inferInstanceAs (DecidableRel (List.Lex (· < ·)))

/-- `BlockLt` is irreflexive. -/
theorem BlockLt.irrefl (p : BlockAddr) : ¬BlockLt p p := by
  induction p with
  | nil => rintro ⟨⟩
  | cons b p ih =>
    rintro (_ | ⟨hlt⟩ | ⟨hlex⟩)
    · exact Bool.lt_irrefl b hlt
    · exact ih hlex

/-- `BlockLt` is transitive. -/
theorem BlockLt.trans {p₁ p₂ p₃ : BlockAddr} (h₁₂ : BlockLt p₁ p₂) (h₂₃ : BlockLt p₂ p₃) :
    BlockLt p₁ p₃ := by
  induction h₁₂ generalizing p₃ with
  | nil => cases h₂₃ <;> exact .nil
  | rel hlt₁₂ =>
    cases h₂₃ with
    | rel hlt₂₃ => exact .rel (_root_.lt_trans hlt₁₂ hlt₂₃)
    | cons _ => exact .rel hlt₁₂
  | cons _ ih =>
    cases h₂₃ with
    | rel hlt₂₃ => exact .rel hlt₂₃
    | cons hlex₂₃ => exact .cons (ih hlex₂₃)

/-- `BlockLt` is asymmetric. -/
theorem BlockLt.asymm {p₁ p₂ : BlockAddr} (h : BlockLt p₁ p₂) : ¬BlockLt p₂ p₁ :=
  fun h' ↦ BlockLt.irrefl p₁ (h.trans h')

/-- `BlockLt` satisfies trichotomy on all block addresses. -/
theorem blockLt_trichotomy (p₁ p₂ : BlockAddr) :
    BlockLt p₁ p₂ ∨ p₁ = p₂ ∨ BlockLt p₂ p₁ := by
  induction p₁ generalizing p₂ with
  | nil =>
    cases p₂ with
    | nil => exact Or.inr (Or.inl rfl)
    | cons _ _ => exact Or.inl .nil
  | cons b₁ p₁ ih =>
    cases p₂ with
    | nil => exact Or.inr (Or.inr .nil)
    | cons b₂ p₂ =>
      cases b₁ <;> cases b₂
      · rcases ih p₂ with h | rfl | h
        exacts [Or.inl (.cons h), Or.inr (Or.inl rfl), Or.inr (Or.inr (.cons h))]
      · exact Or.inl (.rel Bool.false_lt_true)
      · exact Or.inr (Or.inr (.rel Bool.false_lt_true))
      · rcases ih p₂ with h | rfl | h
        exacts [Or.inl (.cons h), Or.inr (Or.inl rfl), Or.inr (Or.inr (.cons h))]

/-- On incomparable block addresses `p₁` and `p₂`, `BlockLt p₂ p₁` holds if and only if `p₂`
branches left (`false`) and `p₁` branches right (`true`) at `lcaAddr p₁ p₂`. -/
theorem blockLt_iff_lcaAddr_prefix {p₁ p₂ : BlockAddr}
    (h₁ : ¬(p₁ <+: p₂)) (h₂ : ¬(p₂ <+: p₁)) :
    BlockLt p₂ p₁ ↔
      lcaAddr p₁ p₂ ++ [false] <+: p₂ ∧ lcaAddr p₁ p₂ ++ [true] <+: p₁ := by
  induction p₁ generalizing p₂ with
  | nil => exact False.elim (h₁ List.nil_prefix)
  | cons b₁ p₁ ih =>
    cases p₂ with
    | nil => exact False.elim (h₂ List.nil_prefix)
    | cons b₂ p₂ =>
      by_cases hb : b₁ = b₂
      · subst hb
        have h₁' : ¬(p₁ <+: p₂) := fun h ↦ h₁ (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        have h₂' : ¬(p₂ <+: p₁) := fun h ↦ h₂ (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
        simp only [lcaAddr_cons_same, List.cons_append, List.cons_prefix_cons, true_and]
        rw [← ih h₁' h₂']
        refine ⟨fun h ↦ ?_, fun h ↦ .cons h⟩
        cases h with
        | rel hlt => exact False.elim (Bool.lt_irrefl b₁ hlt)
        | cons hlex => exact hlex
      · simp only [lcaAddr_cons_ne hb, List.nil_append, List.cons_prefix_cons,
          List.nil_prefix, and_true]
        cases b₁ <;> cases b₂
        · exact False.elim (hb rfl)
        · refine ⟨fun h ↦ ?_, fun ⟨h, _⟩ ↦ by cases h⟩
          cases h with | rel hlt => cases hlt
        · exact ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ ↦ .rel Bool.false_lt_true⟩
        · exact False.elim (hb rfl)

private lemma branch_prefix_cmp {q₁ q₂ p : BlockAddr} {b₁ b₂ : Bool}
    (h₁ : q₁ ++ [b₁] <+: p) (h₂ : q₂ ++ [b₂] <+: p) (hne : b₁ ≠ b₂) :
    q₁ ++ [b₁] <+: q₂ ∨ q₂ ++ [b₂] <+: q₁ := by
  induction q₁ generalizing q₂ p with
  | nil =>
    rcases h₁ with ⟨r₁, rfl⟩
    cases q₂ with
    | nil => rcases h₂ with ⟨r₂, h⟩; cases h; exact False.elim (hne rfl)
    | cons c q₂ => rcases h₂ with ⟨r₂, h⟩; cases h; exact Or.inl ⟨q₂, rfl⟩
  | cons c₁ q₁ ih =>
    rcases h₁ with ⟨r₁, rfl⟩
    cases q₂ with
    | nil => rcases h₂ with ⟨r₂, h⟩; cases h; exact Or.inr ⟨q₁, rfl⟩
    | cons c₂ q₂ =>
      rcases h₂ with ⟨r₂, h⟩
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      rcases ih ⟨r₁, rfl⟩ ⟨r₂, h'⟩ with hlt | hgt
      · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, hlt⟩)
      · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, hgt⟩)

private lemma lcaAddr_of_branch_prefixes {q p₁ p₃ : BlockAddr}
    (h₁ : q ++ [true] <+: p₁) (h₃ : q ++ [false] <+: p₃) :
    ¬(p₁ <+: p₃) ∧ ¬(p₃ <+: p₁) ∧ lcaAddr p₁ p₃ = q := by
  rcases h₁ with ⟨r₁, rfl⟩; rcases h₃ with ⟨r₃, rfl⟩
  simp only [List.append_assoc, List.singleton_append, List.prefix_append_right_inj,
    List.cons_prefix_cons, reduceCtorEq, false_and, not_false_eq_true, lcaAddr_append_same,
    lcaAddr_cons_ne (Ne.symm Bool.false_ne_true), List.append_nil, and_self]

/-- **Transitivity of `AreParallel` across `BlockLt`**: if `AreParallel N p₁ p₂`,
`AreParallel N p₂ p₃`, `BlockLt p₂ p₁`, and `BlockLt p₃ p₂`, then `AreParallel N p₁ p₃`. -/
theorem areParallel_trans_of_blockLt {N : SBWFNet A} {p₁ p₂ p₃ : BlockAddr}
    (h₁₂ : AreParallel N p₁ p₂) (h₂₃ : AreParallel N p₂ p₃)
    (hlt₁₂ : BlockLt p₂ p₁) (hlt₂₃ : BlockLt p₃ p₂) :
    AreParallel N p₁ p₃ := by
  rcases (blockLt_iff_lcaAddr_prefix h₁₂.1 h₁₂.2.1).mp hlt₁₂ with ⟨hq₁₂_L, hq₁₂_R⟩
  rcases (blockLt_iff_lcaAddr_prefix h₂₃.1 h₂₃.2.1).mp hlt₂₃ with ⟨hq₂₃_L, hq₂₃_R⟩
  have h₂₃_pref : lcaAddr p₂ p₃ <+: p₃ := (List.prefix_append _ [false]).trans hq₂₃_L
  have h₁₂_pref : lcaAddr p₁ p₂ <+: p₁ := (List.prefix_append _ [true]).trans hq₁₂_R
  rcases branch_prefix_cmp hq₁₂_L hq₂₃_R Bool.false_ne_true with h12_lt_23 | h23_lt_12
  · rcases lcaAddr_of_branch_prefixes hq₁₂_R (h12_lt_23.trans h₂₃_pref) with ⟨np₁, np₃, hlca⟩
    exact ⟨np₁, np₃, hlca.symm ▸ h₁₂.2.2⟩
  · rcases lcaAddr_of_branch_prefixes (h23_lt_12.trans h₁₂_pref) hq₂₃_L with ⟨np₁, np₃, hlca⟩
    exact ⟨np₁, np₃, hlca.symm ▸ h₂₃.2.2⟩

/-! ### 2. Reduction Rules `(R1)–(R3)` (`ReductionStep`) and Invariants -/

/-- Single-step reduction relation `ReductionStep N` (rules R1, R2, R3) on skip alignments. -/
inductive ReductionStep (N : SBWFNet A) :
    List (SkipAlignMove A) → List (SkipAlignMove A) → Prop where
  | r1 (pre suf : List (SkipAlignMove A)) (p : BlockAddr) (e : A) :
      ReductionStep N (pre ++ [.skip p, .log e] ++ suf) (pre ++ [.log e, .skip p] ++ suf)
  | r2 (pre suf : List (SkipAlignMove A)) (p t : BlockAddr) (ws : List BlockAddr) (e : A) :
      AreParallel N p t → (∀ q ∈ ws, AreParallel N p q) →
      ReductionStep N
        (pre ++ [.skip p] ++ ws.map SkipAlignMove.skip ++ [.sync e t] ++ suf)
        (pre ++ ws.map SkipAlignMove.skip ++ [.sync e t, .skip p] ++ suf)
  | r3 (pre suf : List (SkipAlignMove A)) (p₁ p₂ : BlockAddr) :
      AreParallel N p₁ p₂ → BlockLt p₂ p₁ →
      ReductionStep N
        (pre ++ [.skip p₁, .skip p₂] ++ suf)
        (pre ++ [.skip p₂, .skip p₁] ++ suf)

/-- Uniform redex payload `JumpValid N p mid` jumped past by `.skip p` in `ReductionStep N`. -/
inductive JumpValid (N : SBWFNet A) (p : BlockAddr) : List (SkipAlignMove A) → Prop where
  | r1 (e : A) : JumpValid N p [.log e]
  | r2 (t : BlockAddr) (ws : List BlockAddr) (e : A) :
      AreParallel N p t → (∀ q ∈ ws, AreParallel N p q) →
      JumpValid N p (ws.map SkipAlignMove.skip ++ [.sync e t])
  | r3 (p₂ : BlockAddr) :
      AreParallel N p p₂ → BlockLt p₂ p → JumpValid N p [.skip p₂]

/-- Uniform characterization of `ReductionStep N` via `JumpValid`. -/
theorem reductionStep_iff_jumpValid {N : SBWFNet A} {δ₁ δ₂ : List (SkipAlignMove A)} :
    ReductionStep N δ₁ δ₂ ↔
      ∃ pre p mid suf, JumpValid N p mid ∧
        δ₁ = pre ++ (.skip p :: mid) ++ suf ∧
        δ₂ = pre ++ (mid ++ [.skip p]) ++ suf := by
  constructor
  · rintro (⟨pre, suf, p, e⟩ | ⟨pre, suf, p, t, ws, e, hpt, hws⟩ | ⟨pre, suf, p₁, p₂, hpar, hlt⟩)
    · exact ⟨pre, p, [.log e], suf, .r1 e, by simp, by simp⟩
    · exact ⟨pre, p, ws.map .skip ++ [.sync e t], suf, .r2 t ws e hpt hws,
        by simp [List.append_assoc], by simp [List.append_assoc]⟩
    · exact ⟨pre, p₁, [.skip p₂], suf, .r3 p₂ hpar hlt, by simp, by simp⟩
  · rintro ⟨pre, p, mid, suf, h, rfl, rfl⟩
    cases h with
    | r1 e => simpa using ReductionStep.r1 pre suf p e
    | r2 t ws e hpt hws =>
      simpa [List.append_assoc] using ReductionStep.r2 pre suf p t ws e hpt hws
    | r3 p₂ hpar hlt => simpa using ReductionStep.r3 pre suf p p₂ hpar hlt

private lemma reductionStep_of_jumpValid {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)} (pre : List (SkipAlignMove A)) (p : BlockAddr)
    (mid suf : List (SkipAlignMove A)) (hj : JumpValid N p mid)
    (h₁ : δ₁ = pre ++ (.skip p :: mid) ++ suf)
    (h₂ : δ₂ = pre ++ (mid ++ [.skip p]) ++ suf) :
    ReductionStep N δ₁ δ₂ :=
  reductionStep_iff_jumpValid.mpr ⟨pre, p, mid, suf, hj, h₁, h₂⟩

/-- `ReductionStep N` is closed under prepending a prefix `p` on the left. -/
theorem ReductionStep.append_left {N : SBWFNet A} (p : List (SkipAlignMove A))
    {δ₁ δ₂ : List (SkipAlignMove A)} (h : ReductionStep N δ₁ δ₂) :
    ReductionStep N (p ++ δ₁) (p ++ δ₂) := by
  rcases reductionStep_iff_jumpValid.mp h with ⟨pre, q, mid, suf, hj, rfl, rfl⟩
  exact reductionStep_iff_jumpValid.mpr
    ⟨p ++ pre, q, mid, suf, hj, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- `ReductionStep N` is closed under appending a suffix `s` on the right. -/
theorem ReductionStep.append_right {N : SBWFNet A} {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : ReductionStep N δ₁ δ₂) (s : List (SkipAlignMove A)) :
    ReductionStep N (δ₁ ++ s) (δ₂ ++ s) := by
  rcases reductionStep_iff_jumpValid.mp h with ⟨pre, q, mid, suf, hj, rfl, rfl⟩
  exact reductionStep_iff_jumpValid.mpr
    ⟨pre, q, mid, suf ++ s, hj, by simp [List.append_assoc], by simp [List.append_assoc]⟩

/-- `ReductionStep N` is closed under prepending a single move `m`. -/
theorem ReductionStep.cons {N : SBWFNet A} (m : SkipAlignMove A)
    {δ₁ δ₂ : List (SkipAlignMove A)} (h : ReductionStep N δ₁ δ₂) :
    ReductionStep N (m :: δ₁) (m :: δ₂) := by
  simpa using h.append_left [m]

/-- Multi-step reduction `ReflTransGen (ReductionStep N)` is closed under left append. -/
theorem reflTransGen_reductionStep_append_left {N : SBWFNet A} (p : List (SkipAlignMove A))
    {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : Relation.ReflTransGen (ReductionStep N) δ₁ δ₂) :
    Relation.ReflTransGen (ReductionStep N) (p ++ δ₁) (p ++ δ₂) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.append_left p)

/-- Multi-step reduction `ReflTransGen (ReductionStep N)` is closed under right append. -/
theorem reflTransGen_reductionStep_append_right {N : SBWFNet A}
    {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : Relation.ReflTransGen (ReductionStep N) δ₁ δ₂) (s : List (SkipAlignMove A)) :
    Relation.ReflTransGen (ReductionStep N) (δ₁ ++ s) (δ₂ ++ s) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hstep.append_right s)

/-- `ReductionStep N` preserves sequence length. -/
theorem ReductionStep.length_eq {N : SBWFNet A} {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : ReductionStep N δ₁ δ₂) : δ₂.length = δ₁.length := by
  rcases reductionStep_iff_jumpValid.mp h with ⟨pre, p, mid, suf, _, rfl, rfl⟩
  simp; omega

/-- `ReductionStep N` produces a permutation of the original move sequence. -/
theorem ReductionStep.perm {N : SBWFNet A} {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : ReductionStep N δ₁ δ₂) : δ₂.Perm δ₁ := by
  rcases reductionStep_iff_jumpValid.mp h with ⟨pre, p, mid, suf, _, rfl, rfl⟩
  exact ((List.perm_append_singleton (SkipAlignMove.skip p) mid).append_left pre).append_right suf

/-- `ReductionStep N` preserves `nonSkipProj`. -/
theorem ReductionStep.nonSkipProj_eq {N : SBWFNet A} {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : ReductionStep N δ₁ δ₂) : nonSkipProj δ₂ = nonSkipProj δ₁ := by
  rcases reductionStep_iff_jumpValid.mp h with ⟨pre, p, mid, suf, _, rfl, rfl⟩
  simp [nonSkipProj_append]

/-- `ReductionStep N` preserves `logProj`. -/
theorem ReductionStep.logProj_eq {N : SBWFNet A} {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : ReductionStep N δ₁ δ₂) : logProj δ₂ = logProj δ₁ :=
  logProj_eq_of_nonSkipProj_eq h.nonSkipProj_eq

private lemma skipLang_jump_of_forall_areParallel {N : SBWFNet A} (p : BlockAddr)
    (u : List (ModelStep A)) (hpar : ∀ m ∈ u, AreParallel N p m.addr) :
    ∀ pre suf : List (ModelStep A),
      pre ++ (.skip p :: u) ++ suf ∈ SkipLang N →
      pre ++ (u ++ [.skip p]) ++ suf ∈ SkipLang N := by
  induction u with
  | nil => intro pre suf h; simpa using h
  | cons m u ih =>
    intro pre suf h
    have hm : AreParallel N p m.addr := hpar m List.mem_cons_self
    have hswap : pre ++ [m, .skip p] ++ (u ++ suf) ∈ SkipLang N :=
      skipLang_swap_of_areParallel (m₁ := .skip p) (m₂ := m)
        (by simpa [List.append_assoc] using h) hm
    have hstep := ih (fun m' hm' ↦ hpar m' (List.mem_cons_of_mem m hm'))
      (pre ++ [m]) suf (by simpa [List.append_assoc] using hswap)
    simpa [List.append_assoc] using hstep

private lemma jumpValid_forall_modelProj_areParallel {N : SBWFNet A} {p : BlockAddr}
    {mid : List (SkipAlignMove A)} (h : JumpValid N p mid) :
    ∀ m ∈ modelProj mid, AreParallel N p m.addr := by
  cases h with
  | r1 _ => intro _ hm; simp at hm
  | r2 t ws e hpt hws =>
    intro m hm
    rw [modelProj_append, List.mem_append] at hm
    rcases hm with hm_ws | hm_sync
    · induction ws with
      | nil => simp at hm_ws
      | cons q ws ih =>
        simp only [List.map_cons] at hm_ws
        have hm_ws' : m = ModelStep.skip q ∨ m ∈ modelProj (ws.map SkipAlignMove.skip) := by
          simpa using hm_ws
        rcases hm_ws' with rfl | hrest
        · exact hws q List.mem_cons_self
        · exact ih (fun r hr ↦ hws r (List.mem_cons_of_mem q hr)) hrest
    · have hm_eq : m = ModelStep.sync t e := by simpa using hm_sync
      subst hm_eq; exact hpt
  | r3 p₂ hpar _ =>
    intro m hm
    have hm_eq : m = ModelStep.skip p₂ := by simpa using hm
    subst hm_eq; exact hpar

/-- `ReductionStep N` preserves `IsSkipAlignment N σ`. -/
theorem ReductionStep.isSkipAlignment {N : SBWFNet A} {σ : Trace A}
    {δ₁ δ₂ : List (SkipAlignMove A)}
    (hskip : IsSkipAlignment N σ δ₁) (hstep : ReductionStep N δ₁ δ₂) :
    IsSkipAlignment N σ δ₂ := by
  refine ⟨hstep.logProj_eq.trans hskip.1, ?_⟩
  rcases reductionStep_iff_jumpValid.mp hstep with ⟨pre, p, mid, suf, hj, rfl, rfl⟩
  have hmod := hskip.2
  simp only [modelProj_append] at hmod ⊢
  simpa [List.append_assoc] using
    skipLang_jump_of_forall_areParallel p (modelProj mid)
      (jumpValid_forall_modelProj_areParallel hj) (modelProj pre) (modelProj suf)
      (by simpa [List.append_assoc] using hmod)

/-- Multi-step reduction `ReflTransGen (ReductionStep N)` preserves `IsSkipAlignment N σ` and
`nonSkipProj`. -/
theorem isSkipAlignment_and_nonSkipProj_of_reflTransGen_reductionStep
    {N : SBWFNet A} {σ : Trace A} {δ₁ δ₂ : List (SkipAlignMove A)}
    (hskip : IsSkipAlignment N σ δ₁)
    (hsteps : Relation.ReflTransGen (ReductionStep N) δ₁ δ₂) :
    IsSkipAlignment N σ δ₂ ∧ nonSkipProj δ₂ = nonSkipProj δ₁ := by
  induction hsteps with
  | refl => exact ⟨hskip, rfl⟩
  | tail _ hstep ih => exact ⟨hstep.isSkipAlignment ih.1, hstep.nonSkipProj_eq.trans ih.2⟩

/-! ### 3. Proposition 1: Termination of Reduction Rules -/

/-- Number of inversion pairs `(i, j)` with `i < j` where `δ[i]` is a skip move and `δ[j]` is a
log or synchronous move (`|t₁|` in Proposition 1). -/
@[simp, grind =] def t1Count : List (SkipAlignMove A) → ℕ
  | [] => 0
  | .skip _ :: rest => (nonSkipProj rest).length + t1Count rest
  | .log _ :: rest | .sync _ _ :: rest => t1Count rest

/-- Number of skip moves in `δ` whose block address `q` satisfies `BlockLt q p`. -/
@[simp, grind =] def skipLtCount (p : BlockAddr) : List (SkipAlignMove A) → ℕ
  | [] => 0
  | .skip q :: rest => (if BlockLt q p then 1 else 0) + skipLtCount p rest
  | .log _ :: rest | .sync _ _ :: rest => skipLtCount p rest

/-- Number of skip moves in `δ` whose block address `q` satisfies `BlockLt p q`. -/
@[simp, grind =] def skipGtCount (p : BlockAddr) : List (SkipAlignMove A) → ℕ
  | [] => 0
  | .skip q :: rest => (if BlockLt p q then 1 else 0) + skipGtCount p rest
  | .log _ :: rest | .sync _ _ :: rest => skipGtCount p rest

/-- Number of skip-move inversion pairs `(i, j)` with `i < j`, `δ[i] = .skip p₁`,
`δ[j] = .skip p₂`, and `BlockLt p₂ p₁` (`|t₂|` in Proposition 1). -/
@[simp, grind =] def t2Count : List (SkipAlignMove A) → ℕ
  | [] => 0
  | .skip p :: rest => skipLtCount p rest + t2Count rest
  | .log _ :: rest | .sync _ _ :: rest => t2Count rest

/-- Monotonically decreasing weighting function
`(|δ| + 1) * |t₁| + |t₂|` from the proof of Proposition 1. -/
def reductionWeight (δ : List (SkipAlignMove A)) : ℕ :=
  (δ.length + 1) * t1Count δ + t2Count δ

/-- Definitional expansion of `reductionWeight`. -/
theorem reductionWeight_def (δ : List (SkipAlignMove A)) :
    reductionWeight δ = (δ.length + 1) * t1Count δ + t2Count δ := rfl

private lemma t1Count_append (u v : List (SkipAlignMove A)) :
    t1Count (u ++ v) =
      t1Count u + t1Count v + u.countP SkipAlignMove.isSkip * (nonSkipProj v).length := by
  induction u with
  | nil => simp
  | cons m u ih =>
    cases m
    · simp [ih]
    · simp [ih]
    · simp only [List.cons_append, t1Count, nonSkipProj_append, List.length_append,
        List.countP_cons, SkipAlignMove.isSkip_skip, ↓reduceIte, ih, Nat.add_one_mul]
      omega

private lemma t1Count_jump (pre mid suf : List (SkipAlignMove A)) (p : BlockAddr) :
    t1Count (pre ++ (mid ++ [.skip p]) ++ suf) + (nonSkipProj mid).length =
      t1Count (pre ++ (.skip p :: mid) ++ suf) := by
  have hperm : (mid ++ [SkipAlignMove.skip p]).Perm (SkipAlignMove.skip p :: mid) :=
    List.perm_append_singleton (SkipAlignMove.skip p) mid
  have hcnt_pre := (hperm.append_left pre).countP_eq SkipAlignMove.isSkip
  have hns : nonSkipProj (mid ++ [SkipAlignMove.skip p]) =
      nonSkipProj (SkipAlignMove.skip p :: mid) := by simp [nonSkipProj_append]
  have ha1 := t1Count_append (pre ++ (mid ++ [SkipAlignMove.skip p])) suf
  have ha2 := t1Count_append pre (mid ++ [SkipAlignMove.skip p])
  have hb1 := t1Count_append (pre ++ (SkipAlignMove.skip p :: mid)) suf
  have hb2 := t1Count_append pre (SkipAlignMove.skip p :: mid)
  have hm1 : t1Count (mid ++ [SkipAlignMove.skip p]) = t1Count mid := by
    rw [t1Count_append]; simp
  have hm2 : t1Count (SkipAlignMove.skip p :: mid) =
      (nonSkipProj mid).length + t1Count mid := rfl
  rw [hns] at ha2; rw [hcnt_pre] at ha1; omega

private lemma skipLtCount_append (p : BlockAddr) (u v : List (SkipAlignMove A)) :
    skipLtCount p (u ++ v) = skipLtCount p u + skipLtCount p v := by
  induction u with
  | nil => simp
  | cons m u ih => cases m <;> simp [ih, Nat.add_assoc]

private lemma skipLtCount_perm (p : BlockAddr) {u₁ u₂ : List (SkipAlignMove A)}
    (h : u₁.Perm u₂) : skipLtCount p u₁ = skipLtCount p u₂ := by
  induction h with
  | nil => rfl
  | cons m _ ih => cases m <;> simp [ih]
  | swap m₁ m₂ _ => cases m₁ <;> cases m₂ <;> simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private def crossSkipLt : List (SkipAlignMove A) → List (SkipAlignMove A) → ℕ
  | [], _ => 0
  | .skip p :: u, v => skipLtCount p v + crossSkipLt u v
  | .log _ :: u, v | .sync _ _ :: u, v => crossSkipLt u v

private lemma crossSkipLt_perm_right (u : List (SkipAlignMove A)) {v₁ v₂ : List (SkipAlignMove A)}
    (h : v₁.Perm v₂) : crossSkipLt u v₁ = crossSkipLt u v₂ := by
  induction u with
  | nil => rfl
  | cons m u ih => cases m <;> simp [crossSkipLt, ih, skipLtCount_perm _ h]

private lemma crossSkipLt_perm_left {u₁ u₂ : List (SkipAlignMove A)} (h : u₁.Perm u₂)
    (v : List (SkipAlignMove A)) : crossSkipLt u₁ v = crossSkipLt u₂ v := by
  induction h with
  | nil => rfl
  | cons m _ ih => cases m <;> simp [crossSkipLt, ih]
  | swap m₁ m₂ _ => cases m₁ <;> cases m₂ <;> simp [crossSkipLt, Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma t2Count_append (u v : List (SkipAlignMove A)) :
    t2Count (u ++ v) = t2Count u + t2Count v + crossSkipLt u v := by
  induction u with
  | nil => simp [crossSkipLt]
  | cons m u ih =>
    cases m
    · simp [crossSkipLt, ih]
    · simp [crossSkipLt, ih]
    · simp only [List.cons_append, t2Count, skipLtCount_append, crossSkipLt, ih]; omega

private lemma t2Count_append_singleton_skip (mid : List (SkipAlignMove A)) (p : BlockAddr) :
    t2Count (mid ++ [.skip p]) = t2Count mid + skipGtCount p mid := by
  induction mid with
  | nil => simp
  | cons m mid ih =>
    cases m
    · simp [ih]
    · simp [ih]
    · simp only [List.cons_append, t2Count, skipLtCount_append, skipLtCount, skipGtCount, ih]
      omega

private lemma t2Count_jump (pre mid suf : List (SkipAlignMove A)) (p : BlockAddr) :
    t2Count (pre ++ (mid ++ [.skip p]) ++ suf) + skipLtCount p mid =
      t2Count (pre ++ (.skip p :: mid) ++ suf) + skipGtCount p mid := by
  have hperm : (mid ++ [SkipAlignMove.skip p]).Perm (SkipAlignMove.skip p :: mid) :=
    List.perm_append_singleton (SkipAlignMove.skip p) mid
  have hperm_pre : (pre ++ (mid ++ [SkipAlignMove.skip p])).Perm
      (pre ++ (SkipAlignMove.skip p :: mid)) := hperm.append_left pre
  have h1 := crossSkipLt_perm_right pre hperm
  have h2 := crossSkipLt_perm_left hperm_pre suf
  have ha1 := t2Count_append (pre ++ (mid ++ [SkipAlignMove.skip p])) suf
  have ha2 := t2Count_append pre (mid ++ [SkipAlignMove.skip p])
  have hb1 := t2Count_append (pre ++ (SkipAlignMove.skip p :: mid)) suf
  have hb2 := t2Count_append pre (SkipAlignMove.skip p :: mid)
  have hm1 := t2Count_append_singleton_skip mid p
  have hm2 : t2Count (SkipAlignMove.skip p :: mid) = skipLtCount p mid + t2Count mid := rfl
  omega

private lemma skipGtCount_map_skip_append_sync_le (p t : BlockAddr) (ws : List BlockAddr) (e : A) :
    skipGtCount p (ws.map SkipAlignMove.skip ++ [.sync e t]) ≤ ws.length := by
  induction ws with
  | nil => simp
  | cons q ws ih =>
    simp only [List.map_cons, List.cons_append, skipGtCount, List.length_cons]
    split_ifs <;> omega

private lemma length_nonSkipProj_map_skip_append_sync (ws : List BlockAddr) (e : A)
    (t : BlockAddr) :
    (nonSkipProj (ws.map SkipAlignMove.skip ++ [SkipAlignMove.sync e t])).length = 1 := by
  induction ws with | nil => rfl | cons _ _ ih => simpa using ih

/-- Every application of `ReductionStep N` strictly decreases `reductionWeight`. -/
theorem ReductionStep.reductionWeight_lt {N : SBWFNet A} {δ₁ δ₂ : List (SkipAlignMove A)}
    (h : ReductionStep N δ₁ δ₂) : reductionWeight δ₂ < reductionWeight δ₁ := by
  have hlen := h.length_eq
  rcases reductionStep_iff_jumpValid.mp h with ⟨pre, p, mid, suf, hj, hδ₁, hδ₂⟩
  have ht1 := t1Count_jump pre mid suf p
  have ht2 := t2Count_jump pre mid suf p
  rw [reductionWeight_def, reductionWeight_def, hlen, hδ₁, hδ₂]
  have hmul :
      ((pre ++ (.skip p :: mid) ++ suf).length + 1) *
        t1Count (pre ++ (.skip p :: mid) ++ suf) =
      ((pre ++ (.skip p :: mid) ++ suf).length + 1) *
        t1Count (pre ++ (mid ++ [.skip p]) ++ suf) +
      ((pre ++ (.skip p :: mid) ++ suf).length + 1) * (nonSkipProj mid).length := by
    rw [← ht1, Nat.mul_add]
  cases hj with
  | r1 e =>
    simp only [nonSkipProj_cons_log, nonSkipProj_nil, List.length_singleton,
      skipLtCount, skipGtCount, Nat.mul_one] at hmul ht2
    omega
  | r2 t ws e _ _ =>
    have hns := length_nonSkipProj_map_skip_append_sync ws e t
    have hgt := skipGtCount_map_skip_append_sync_le p t ws e
    have hws_lt : ws.length <
        (pre ++ (SkipAlignMove.skip p ::
          (ws.map SkipAlignMove.skip ++ [SkipAlignMove.sync e t])) ++ suf).length := by
      simp; omega
    rw [hns, Nat.mul_one] at hmul
    omega
  | r3 p₂ _ hlt =>
    have hnlt : ¬BlockLt p p₂ := hlt.asymm
    simp only [nonSkipProj_cons_skip, nonSkipProj_nil, List.length_nil, skipLtCount,
      skipGtCount, hlt, hnlt, ↓reduceIte, Nat.mul_zero] at hmul ht2
    omega

/-- **Proposition 1**: Repeated application of the reduction rules
`ReductionStep N` to any skip alignment is terminating (strongly normalizing). -/
theorem isTerminating_reductionStep (N : SBWFNet A) :
    Relation.IsTerminating (ReductionStep N (A := A)) :=
  Subrelation.wf (fun h ↦ h.reductionWeight_lt) (InvImage.wf reductionWeight wellFounded_lt)

/-! ### 4. Proposition 2: Local Confluence and Newman's Lemma -/

private lemma append_eq_append_of_le {α : Type*} {l₁ r₁ l₂ r₂ : List α}
    (h : l₁ ++ r₁ = l₂ ++ r₂) (hle : l₁.length ≤ l₂.length) :
    ∃ d, l₂ = l₁ ++ d ∧ r₁ = d ++ r₂ := by
  induction l₁ generalizing l₂ with
  | nil => exact ⟨l₂, by simp, by simpa using h⟩
  | cons x l₁ ih =>
    cases l₂ with
    | nil => simp at hle
    | cons y l₂ =>
      simp only [List.cons_append, List.cons.injEq, List.length_cons] at h hle
      rcases h with ⟨rfl, h₂⟩
      rcases ih h₂ (by omega) with ⟨d, rfl, rfl⟩
      exact ⟨d, rfl, rfl⟩

private lemma append_eq_append_cons_of_lt {α : Type*} {l₁ r₁ l₂ r₂ : List α} {x : α}
    (h : l₁ ++ r₁ = l₂ ++ (x :: r₂)) (hlt : l₂.length < l₁.length) :
    ∃ d, l₁ = l₂ ++ (x :: d) ∧ d ++ r₁ = r₂ := by
  have h' : (l₂ ++ [x]) ++ r₂ = l₁ ++ r₁ := by simpa [List.append_assoc] using h.symm
  rcases append_eq_append_of_le h' (by simp; omega) with ⟨d, rfl, rfl⟩
  exact ⟨d, by simp [List.append_assoc], rfl⟩

private lemma map_skip_append_sync_eq_append_cons_skip
    {ws : List BlockAddr} {e : A} {t : BlockAddr}
    {pre' rest : List (SkipAlignMove A)} {p₂ : BlockAddr}
    (h : ws.map SkipAlignMove.skip ++ [.sync e t] = pre' ++ (.skip p₂ :: rest)) :
    ∃ u v : List BlockAddr,
      ws = u ++ p₂ :: v ∧
      pre' = u.map SkipAlignMove.skip ∧
      rest = v.map SkipAlignMove.skip ++ [.sync e t] := by
  induction ws generalizing pre' with
  | nil =>
    cases pre' with
    | nil => simp at h
    | cons x pre'' =>
      simp only [List.map_nil, List.nil_append, List.cons_append, List.cons.injEq] at h
      have := congrArg List.length h.2; simp at this
  | cons q ws ih =>
    cases pre' with
    | nil =>
      simp only [List.map_cons, List.cons_append, List.nil_append, List.cons.injEq,
        SkipAlignMove.skip.injEq] at h
      exact ⟨[], ws, by simp [h.1], rfl, h.2.symm⟩
    | cons x pre'' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      rcases ih h.2 with ⟨u, v, rfl, rfl, rfl⟩
      exact ⟨q :: u, v, rfl, by simp [h.1], rfl⟩

private lemma map_skip_append_sync_append_eq_iff
    {ws₁ ws₂ : List BlockAddr} {e₁ e₂ : A} {t₁ t₂ : BlockAddr}
    {suf₁ suf₂ : List (SkipAlignMove A)}
    (h : ws₁.map SkipAlignMove.skip ++ [.sync e₁ t₁] ++ suf₁ =
         ws₂.map SkipAlignMove.skip ++ [.sync e₂ t₂] ++ suf₂) :
    ws₁ = ws₂ ∧ e₁ = e₂ ∧ t₁ = t₂ ∧ suf₁ = suf₂ := by
  induction ws₁ generalizing ws₂ with
  | nil =>
    cases ws₂ with
    | nil =>
      simp only [List.map_nil, List.nil_append, List.singleton_append, List.cons.injEq,
        SkipAlignMove.sync.injEq] at h
      exact ⟨rfl, h.1.1, h.1.2, h.2⟩
    | cons _ _ => simp at h
  | cons p ws₁ ih =>
    cases ws₂ with
    | nil => simp at h
    | cons q ws₂ =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq,
        SkipAlignMove.skip.injEq] at h
      rcases ih h.2 with ⟨rfl, rfl, rfl, rfl⟩
      exact ⟨by simp [h.1], rfl, rfl, rfl⟩

private lemma joinable_append_left {N : SBWFNet A} (p : List (SkipAlignMove A))
    {δ₁ δ₂ : List (SkipAlignMove A)} (h : Relation.Joinable (ReductionStep N) δ₁ δ₂) :
    Relation.Joinable (ReductionStep N) (p ++ δ₁) (p ++ δ₂) := by
  rcases h with ⟨d, h₁, h₂⟩
  exact ⟨p ++ d, reflTransGen_reductionStep_append_left p h₁,
    reflTransGen_reductionStep_append_left p h₂⟩

private lemma joinable_head_same {N : SBWFNet A} {p : BlockAddr}
    {mid₁ mid₂ suf₁ suf₂ : List (SkipAlignMove A)}
    (h₁ : JumpValid N p mid₁) (h₂ : JumpValid N p mid₂)
    (heq : mid₁ ++ suf₁ = mid₂ ++ suf₂) :
    Relation.Joinable (ReductionStep N)
      ((mid₁ ++ [.skip p]) ++ suf₁) ((mid₂ ++ [.skip p]) ++ suf₂) := by
  cases h₁ with
  | r1 e₁ =>
    cases h₂ with
    | r1 e₂ =>
      simp only [List.singleton_append, List.cons.injEq, SkipAlignMove.log.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩; exact Relation.Joinable.refl _ _
    | r2 _ ws₂ _ _ _ => cases ws₂ <;> simp at heq
    | r3 _ _ _ => simp at heq
  | r2 t₁ ws₁ e₁ hpt₁ hws₁ =>
    cases h₂ with
    | r1 _ => cases ws₁ <;> simp at heq
    | r2 _ _ _ _ _ =>
      rcases map_skip_append_sync_append_eq_iff heq with ⟨rfl, rfl, rfl, rfl⟩
      exact Relation.Joinable.refl _ _
    | r3 q _ _ =>
      cases ws₁ with
      | nil => simp at heq
      | cons q' ws' =>
        simp only [List.map_cons, List.cons_append,
          List.cons.injEq, SkipAlignMove.skip.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨_, .refl, .single (reductionStep_of_jumpValid [.skip q'] p
          (ws'.map SkipAlignMove.skip ++ [.sync e₁ t₁]) suf₁
          (.r2 t₁ ws' e₁ hpt₁ (fun r hr ↦ hws₁ r (List.mem_cons_of_mem q' hr)))
          (by simp [List.append_assoc]) (by simp [List.append_assoc]))⟩
  | r3 q₁ _ _ =>
    cases h₂ with
    | r1 _ => simp at heq
    | r2 t₂ ws₂ e₂ hpt₂ hws₂ =>
      cases ws₂ with
      | nil => simp at heq
      | cons q' ws' =>
        simp only [List.map_cons, List.cons_append,
          List.cons.injEq, SkipAlignMove.skip.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact ⟨_, .single (reductionStep_of_jumpValid [.skip q₁] p
          (ws'.map SkipAlignMove.skip ++ [.sync e₂ t₂]) suf₂
          (.r2 t₂ ws' e₂ hpt₂ (fun r hr ↦ hws₂ r (List.mem_cons_of_mem q₁ hr)))
          (by simp [List.append_assoc]) (by simp [List.append_assoc])), .refl⟩
    | r3 _ _ _ =>
      simp only [List.singleton_append, List.cons.injEq, SkipAlignMove.skip.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩; exact Relation.Joinable.refl _ _

private lemma joinable_head_overlap {N : SBWFNet A} {p₁ p₂ : BlockAddr}
    {mid₁ mid₂ pre' suf₁ suf₂ : List (SkipAlignMove A)}
    (h₁ : JumpValid N p₁ mid₁) (h₂ : JumpValid N p₂ mid₂)
    (heq : mid₁ ++ suf₁ = pre' ++ (.skip p₂ :: mid₂) ++ suf₂)
    (hlt : pre'.length < mid₁.length) :
    Relation.Joinable (ReductionStep N)
      ((mid₁ ++ [.skip p₁]) ++ suf₁)
      (.skip p₁ :: (pre' ++ (mid₂ ++ [.skip p₂]) ++ suf₂)) := by
  rcases append_eq_append_cons_of_lt (by simpa [List.append_assoc] using heq) hlt with
    ⟨rest, hmid₁, hrest⟩
  cases h₁ with
  | r1 _ =>
    cases pre' with
    | nil => simp at hmid₁
    | cons _ _ => have := congrArg List.length hmid₁; simp at this
  | r3 p₂' hpar₁₂ hlt₁₂ =>
    have hpre_nil : pre' = [] ∧ p₂' = p₂ ∧ rest = [] := by
      cases pre' with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, SkipAlignMove.skip.injEq] at hmid₁
        exact ⟨rfl, hmid₁.1, hmid₁.2.symm⟩
      | cons _ _ => have := congrArg List.length hmid₁; simp at this
    rcases hpre_nil with ⟨rfl, rfl, rfl⟩
    simp only [List.nil_append] at hrest; subst hrest
    cases h₂ with
    | r1 e =>
      have s1 : ReductionStep N (([.skip p₂'] ++ [.skip p₁]) ++ ([.log e] ++ suf₂))
          ([.skip p₂', .log e, .skip p₁] ++ suf₂) :=
        reductionStep_of_jumpValid [.skip p₂'] p₁ [.log e] suf₂ (.r1 e) (by simp) (by simp)
      have s2 : ReductionStep N ([.skip p₂', .log e, .skip p₁] ++ suf₂)
          ([.log e, .skip p₂', .skip p₁] ++ suf₂) :=
        reductionStep_of_jumpValid [] p₂' [.log e] (.skip p₁ :: suf₂) (.r1 e) (by simp) (by simp)
      have t1 : ReductionStep N (.skip p₁ :: ([] ++ ([.log e] ++ [.skip p₂']) ++ suf₂))
          ([.log e, .skip p₁, .skip p₂'] ++ suf₂) :=
        reductionStep_of_jumpValid [] p₁ [.log e] (.skip p₂' :: suf₂) (.r1 e) (by simp) (by simp)
      have t2 : ReductionStep N ([.log e, .skip p₁, .skip p₂'] ++ suf₂)
          ([.log e, .skip p₂', .skip p₁] ++ suf₂) :=
        reductionStep_of_jumpValid [.log e] p₁ [.skip p₂'] suf₂ (.r3 p₂' hpar₁₂ hlt₁₂)
          (by simp) (by simp)
      exact ⟨[.log e, .skip p₂', .skip p₁] ++ suf₂,
        Relation.ReflTransGen.tail (.single s1) s2,
        Relation.ReflTransGen.tail (.single t1) t2⟩
    | r2 t ws₂ e hpt₂ hws₂ =>
      exact ⟨_, .single (reductionStep_of_jumpValid [] p₂'
        ((p₁ :: ws₂).map SkipAlignMove.skip ++ [.sync e t]) suf₂
        (.r2 t (p₁ :: ws₂) e hpt₂ (fun r hr ↦ by
          rcases List.mem_cons.mp hr with rfl | hr'
          exacts [hpar₁₂.symm, hws₂ r hr']))
        (by simp [List.append_assoc]) (by simp [List.append_assoc])), .refl⟩
    | r3 p₃ hpar₂₃ hlt₂₃ =>
      have hpar₁₃ : AreParallel N p₁ p₃ :=
        areParallel_trans_of_blockLt hpar₁₂ hpar₂₃ hlt₁₂ hlt₂₃
      have hlt₁₃ : BlockLt p₃ p₁ := hlt₂₃.trans hlt₁₂
      have s1 : ReductionStep N (([.skip p₂'] ++ [.skip p₁]) ++ ([.skip p₃] ++ suf₂))
          ([.skip p₂', .skip p₃, .skip p₁] ++ suf₂) :=
        reductionStep_of_jumpValid [.skip p₂'] p₁ [.skip p₃] suf₂
          (.r3 p₃ hpar₁₃ hlt₁₃) (by simp) (by simp)
      have s2 : ReductionStep N ([.skip p₂', .skip p₃, .skip p₁] ++ suf₂)
          ([.skip p₃, .skip p₂', .skip p₁] ++ suf₂) :=
        reductionStep_of_jumpValid [] p₂' [.skip p₃] (.skip p₁ :: suf₂)
          (.r3 p₃ hpar₂₃ hlt₂₃) (by simp) (by simp)
      have t1 : ReductionStep N (.skip p₁ :: ([] ++ ([.skip p₃] ++ [.skip p₂']) ++ suf₂))
          ([.skip p₃, .skip p₁, .skip p₂'] ++ suf₂) :=
        reductionStep_of_jumpValid [] p₁ [.skip p₃] (.skip p₂' :: suf₂)
          (.r3 p₃ hpar₁₃ hlt₁₃) (by simp) (by simp)
      have t2 : ReductionStep N ([.skip p₃, .skip p₁, .skip p₂'] ++ suf₂)
          ([.skip p₃, .skip p₂', .skip p₁] ++ suf₂) :=
        reductionStep_of_jumpValid [.skip p₃] p₁ [.skip p₂'] suf₂
          (.r3 p₂' hpar₁₂ hlt₁₂) (by simp) (by simp)
      exact ⟨[.skip p₃, .skip p₂', .skip p₁] ++ suf₂,
        Relation.ReflTransGen.tail (.single s1) s2,
        Relation.ReflTransGen.tail (.single t1) t2⟩
  | r2 t₁ ws₁ e₁ hpt₁ hws₁ =>
    rcases map_skip_append_sync_eq_append_cons_skip hmid₁ with ⟨u, v, rfl, rfl, rfl⟩
    cases h₂ with
    | r1 _ => cases v <;> simp at hrest
    | r3 q hpar₂q hlt₂q =>
      cases v with
      | nil => simp at hrest
      | cons q' v' =>
        simp only [List.map_cons, List.cons_append,
          List.cons.injEq, SkipAlignMove.skip.injEq] at hrest
        rcases hrest with ⟨rfl, rfl⟩
        refine ⟨u.map SkipAlignMove.skip ++ [.skip q', .skip p₂] ++
          v'.map SkipAlignMove.skip ++ [.sync e₁ t₁, .skip p₁] ++ suf₁,
          .single (reductionStep_of_jumpValid (u.map SkipAlignMove.skip) p₂ [.skip q']
            (v'.map SkipAlignMove.skip ++ [.sync e₁ t₁, .skip p₁] ++ suf₁)
            (.r3 q' hpar₂q hlt₂q) (by simp [List.append_assoc]) (by simp [List.append_assoc])),
          .single (reductionStep_of_jumpValid [] p₁
            ((u ++ q' :: p₂ :: v').map SkipAlignMove.skip ++ [.sync e₁ t₁]) suf₁
            (.r2 t₁ (u ++ q' :: p₂ :: v') e₁ hpt₁ (fun r hr ↦ by
              apply hws₁; simp only [List.mem_append, List.mem_cons] at hr ⊢; tauto))
            (by simp [List.append_assoc]) (by simp [List.append_assoc]))⟩
    | r2 t₂ ws₂ e₂ hpt₂ hws₂ =>
      rcases map_skip_append_sync_append_eq_iff (by simpa [List.append_assoc] using hrest) with
        ⟨rfl, rfl, rfl, rfl⟩
      have s1 : ReductionStep N
          (((u ++ p₂ :: v).map SkipAlignMove.skip ++ [.sync e₁ t₁] ++ [.skip p₁]) ++ suf₁)
          (u.map SkipAlignMove.skip ++ v.map SkipAlignMove.skip ++
            [.sync e₁ t₁, .skip p₂, .skip p₁] ++ suf₁) :=
        reductionStep_of_jumpValid (u.map SkipAlignMove.skip) p₂
          (v.map SkipAlignMove.skip ++ [.sync e₁ t₁]) (.skip p₁ :: suf₁)
          (.r2 t₁ v e₁ hpt₂ hws₂) (by simp [List.append_assoc]) (by simp [List.append_assoc])
      have t1 : ReductionStep N
          (.skip p₁ :: (u.map SkipAlignMove.skip ++
            (v.map SkipAlignMove.skip ++ [.sync e₁ t₁] ++ [.skip p₂]) ++ suf₁))
          (u.map SkipAlignMove.skip ++ v.map SkipAlignMove.skip ++
            [.sync e₁ t₁, .skip p₁, .skip p₂] ++ suf₁) :=
        reductionStep_of_jumpValid [] p₁
          ((u ++ v).map SkipAlignMove.skip ++ [.sync e₁ t₁]) (.skip p₂ :: suf₁)
          (.r2 t₁ (u ++ v) e₁ hpt₁ (fun r hr ↦ by
            apply hws₁; simp only [List.mem_append, List.mem_cons] at hr ⊢; tauto))
          (by simp [List.append_assoc]) (by simp [List.append_assoc])
      have hpar₁₂ : AreParallel N p₁ p₂ := hws₁ p₂ (by simp)
      rcases blockLt_trichotomy p₁ p₂ with hlt₁₂ | rfl | hlt₂₁
      · exact ⟨_, Relation.ReflTransGen.tail (.single s1)
          (reductionStep_of_jumpValid
            (u.map SkipAlignMove.skip ++ v.map SkipAlignMove.skip ++ [.sync e₁ t₁])
            p₂ [.skip p₁] suf₁ (.r3 p₁ hpar₁₂.symm hlt₁₂)
            (by simp [List.append_assoc]) (by simp [List.append_assoc])), .single t1⟩
      · exact False.elim (hpar₁₂.ne rfl)
      · exact ⟨_, .single s1, Relation.ReflTransGen.tail (.single t1)
          (reductionStep_of_jumpValid
            (u.map SkipAlignMove.skip ++ v.map SkipAlignMove.skip ++ [.sync e₁ t₁])
            p₁ [.skip p₂] suf₁ (.r3 p₂ hpar₁₂ hlt₂₁)
            (by simp [List.append_assoc]) (by simp [List.append_assoc]))⟩

private lemma joinable_of_jumpValid_le {N : SBWFNet A}
    {pre₁ pre₂ mid₁ mid₂ suf₁ suf₂ : List (SkipAlignMove A)} {p₁ p₂ : BlockAddr}
    (h₁ : JumpValid N p₁ mid₁) (h₂ : JumpValid N p₂ mid₂)
    (heq : pre₁ ++ (.skip p₁ :: mid₁) ++ suf₁ = pre₂ ++ (.skip p₂ :: mid₂) ++ suf₂)
    (hle : pre₁.length ≤ pre₂.length) :
    Relation.Joinable (ReductionStep N)
      (pre₁ ++ (mid₁ ++ [.skip p₁]) ++ suf₁)
      (pre₂ ++ (mid₂ ++ [.skip p₂]) ++ suf₂) := by
  rcases append_eq_append_of_le (by simpa [List.append_assoc] using heq) hle with ⟨d, rfl, hd⟩
  have h1 : pre₁ ++ (mid₁ ++ [.skip p₁]) ++ suf₁ =
      pre₁ ++ ((mid₁ ++ [.skip p₁]) ++ suf₁) := by simp [List.append_assoc]
  have h2 : (pre₁ ++ d) ++ (mid₂ ++ [.skip p₂]) ++ suf₂ =
      pre₁ ++ (d ++ (mid₂ ++ [.skip p₂]) ++ suf₂) := by simp [List.append_assoc]
  rw [h1, h2]
  apply joinable_append_left pre₁
  cases d with
  | nil =>
    simp only [List.nil_append, List.cons.injEq, SkipAlignMove.skip.injEq] at hd
    rcases hd with ⟨rfl, hd'⟩
    exact joinable_head_same h₁ h₂ hd'
  | cons x pre' =>
    simp only [List.cons_append, List.cons.injEq] at hd
    rcases hd with ⟨rfl, hd'⟩
    by_cases hmid_le : mid₁.length ≤ pre'.length
    · rcases append_eq_append_of_le hd' hmid_le with ⟨gap, rfl, rfl⟩
      exact ⟨(mid₁ ++ [.skip p₁]) ++ gap ++ (mid₂ ++ [.skip p₂]) ++ suf₂,
        .single (reductionStep_of_jumpValid ((mid₁ ++ [.skip p₁]) ++ gap) p₂ mid₂ suf₂ h₂
          (by simp [List.append_assoc]) (by simp [List.append_assoc])),
        .single (reductionStep_of_jumpValid [] p₁ mid₁ (gap ++ (mid₂ ++ [.skip p₂]) ++ suf₂) h₁
          (by simp [List.append_assoc]) (by simp [List.append_assoc]))⟩
    · exact joinable_head_overlap h₁ h₂ (by simpa [List.append_assoc] using hd') (by omega)

/-- **Proposition 2**: The reduction rules `ReductionStep N` are locally
confluent. -/
theorem isLocallyConfluent_reductionStep (N : SBWFNet A) :
    Relation.IsLocallyConfluent (ReductionStep N (A := A)) := by
  intro δ δ₁ δ₂ hstep₁ hstep₂
  rcases reductionStep_iff_jumpValid.mp hstep₁ with ⟨pre₁, p₁, mid₁, suf₁, h₁, rfl, rfl⟩
  rcases reductionStep_iff_jumpValid.mp hstep₂ with ⟨pre₂, p₂, mid₂, suf₂, h₂, heq, rfl⟩
  rcases Nat.le_total pre₁.length pre₂.length with hle | hle
  · exact joinable_of_jumpValid_le h₁ h₂ heq hle
  · exact (joinable_of_jumpValid_le h₂ h₁ heq.symm hle).symm

/-- **Canonicity (Newman's Lemma)**: The reduction rules `ReductionStep N` are globally
confluent. -/
theorem isConfluent_reductionStep (N : SBWFNet A) :
    Relation.IsConfluent (ReductionStep N (A := A)) :=
  Relation.isConfluent_of_isTerminating_of_isLocallyConfluent
    (isTerminating_reductionStep N) (isLocallyConfluent_reductionStep N)

/-- The reduction rules `ReductionStep N` satisfy the Church–Rosser property. -/
theorem isChurchRosser_reductionStep (N : SBWFNet A) :
    Relation.IsChurchRosser (ReductionStep N (A := A)) :=
  (isConfluent_reductionStep N).isChurchRosser

/-- **Uniqueness of Reduction Normal Form**: Every skip alignment $\delta$ has a unique normal form
under `ReductionStep N`. -/
theorem reductionNormalForm_unique (N : SBWFNet A)
    {δ δ₁ δ₂ : List (SkipAlignMove A)}
    (h₁ : Relation.HasNormalForm (ReductionStep N) δ δ₁)
    (h₂ : Relation.HasNormalForm (ReductionStep N) δ δ₂) : δ₁ = δ₂ :=
  Relation.normalForm_unique_of_isConfluent (isConfluent_reductionStep N) h₁ h₂

/-- Existence and uniqueness of a `ReductionStep N`-normal form for every skip alignment
$\delta$. -/
theorem existsUnique_reductionNormalForm (N : SBWFNet A) (δ : List (SkipAlignMove A)) :
    ∃! δ', Relation.HasNormalForm (ReductionStep N) δ δ' := by
  rcases Relation.exists_hasNormalForm_of_isTerminating (isTerminating_reductionStep N) δ with
    ⟨δ', hδ'⟩
  exact ⟨δ', hδ', fun δ'' hδ'' ↦ reductionNormalForm_unique N hδ'' hδ'⟩

end Papers.arxiv_2506_10345

end
