module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suyash Gupta, Dakai Kang, Dahlia Malkhi,
   Mohammad Sadoghi, "Carry the Tail in Consensus Protocols", arXiv:2508.12173,
   https://arxiv.org/abs/2508.12173. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12173.Defs
import Mathlib.Tactic.Linarith

/-!
# Carry-the-Tail Consensus Safety Proofs (Appendix A, Lemmas 1–2, Corollary 1, Theorem 2)

This module proves all unconditional safety guarantees of **Carry-the-Tail** from Appendix A of
Gupta, Kang, Malkhi, and Sadoghi, *"Carry the Tail in Consensus Protocols"*
(`arXiv:2508.12173`, `main.tex:1116-1185`), strictly under
standard Lean axioms and without any partial-synchrony or GST assumption.

## Main results

* `Papers.arxiv_2508_12173.qc_unique_per_view`, `honest_locks_same_view_eq`:
  **Lemma 1** (`lem:no-equivocation`, `main.tex:1118-1121`) — any two valid QCs of the same
  view certify the same block; in particular, honest replicas locking certificates of the same
  view lock identical certificates.
* `Papers.arxiv_2508_12173.qc_extends_of_consecutive_qc`,
  `no_conflicting_qc_above_consecutive`:
  **Lemma 2** (`lem:no-conflict-cert`, `main.tex:1137-1140`) — once a valid `QC(v + 1)`
  directly extends `QC(v)`, every valid `QC(w)` with `w > v` extends `QC(v)` (no conflicting
  certificate of higher view can exist).
* `Papers.arxiv_2508_12173.committed_blocks_non_conflicting`:
  **Corollary 1** (`cor:unique-commit`, `main.tex:1155-1157`) — no two conflicting blocks can
  be committed by honest replicas.
* `Papers.arxiv_2508_12173.consensus_safety`, `consensus_safety_chain`,
  `consensus_safety_trace`:
  **Theorem 2** (`main.tex:1168-1171`) — in any system with `n ≥ 3f + 1` replicas (`|F| ≤ f`),
  if two honest replicas commit blocks `A` and `B` at the same ledger position `k`, then `A = B`.
-/

public section

namespace Papers.arxiv_2508_12173

open Finset

section Safety

variable {P V : Type*} [Fintype P] [DecidableEq P]
  {leader : ℕ → P} {f ρ : ℕ} {F : Finset P}

/-- **Lemma 1** (`lem:no-equivocation`, `main.tex:1118-1121`), general QC uniqueness:
in any reachable Carry-the-Tail configuration with `n ≥ 3f + 1` and `|F| ≤ f`, any two valid
QCs of the same view certify the same block. -/
theorem qc_unique_per_view (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {st : CarryState P V} (hr : CarryReachable leader f ρ F st)
    {b₁ b₂ : Block P V} {vs₁ vs₂ : Finset P}
    (hqc₁ : HasValidQC f st.network b₁ vs₁) (hqc₂ : HasValidQC f st.network b₂ vs₂)
    (hview : b₁.view = b₂.view) : b₁ = b₂ := by
  have hinv := hr.inv
  rcases hqc₁ with rfl | ⟨hv₁, _, hcard₁, hvot₁⟩
  · rcases hqc₂ with rfl | ⟨hv₂, _, _, _⟩
    · rfl
    · simp at hview; omega
  · rcases hqc₂ with rfl | ⟨_, _, hcard₂, hvot₂⟩
    · simp at hview; omega
    · obtain ⟨p, hp, hhon⟩ := quorum_inter_honest hn hF hcard₁ hcard₂
      have hp₁ := hvot₁ p (Finset.mem_of_mem_inter_left hp)
      have hp₂ := hvot₂ p (Finset.mem_of_mem_inter_right hp)
      exact hinv.honest_vote_unique hhon hp₁ hp₂ hview

/-- **Lemma 1** (`lem:no-equivocation`, `main.tex:1118-1121`), lock formulation:
if two honest replicas `r₁, r₂ ∉ F` lock certificates of the same view `v`, their locked
blocks are equal. -/
theorem honest_locks_same_view_eq (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {st : CarryState P V} (hr : CarryReachable leader f ρ F st)
    {r₁ r₂ : P} (hr₁ : r₁ ∉ F) (hr₂ : r₂ ∉ F) {v : ℕ}
    (hv₁ : (st.replicas r₁).lock.view = v) (hv₂ : (st.replicas r₂).lock.view = v) :
    (st.replicas r₁).lock = (st.replicas r₂).lock := by
  have hinv := hr.inv
  exact qc_unique_per_view hn hF hr (hinv.lock_valid r₁ hr₁).1 (hinv.lock_valid r₂ hr₂).1
    (hv₁.trans hv₂.symm)

/-- **Lemma 2** (`lem:no-conflict-cert`, `main.tex:1137-1140`), extension form:
if a valid certificate `QC(v + 1)` directly extends `QC(v)` (`b₁.qcBlock = b₀` with
`b₁.view = b₀.view + 1`), then every valid certificate `QC(w)` of view `w > v` certifies a
block `bw` that extends `b₀` (`bw.Extends b₀`). -/
theorem qc_extends_of_consecutive_qc (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {st : CarryState P V} (hr : CarryReachable leader f ρ F st)
    {b₀ b₁ : Block P V} {vs₀ vs₁ : Finset P}
    (hqc₀ : HasValidQC f st.network b₀ vs₀) (hqc₁ : HasValidQC f st.network b₁ vs₁)
    (hconsec : b₁.view = b₀.view + 1) (hlink : b₁.qcBlock = b₀) :
    ∀ w, b₀.view < w → ∀ (bw : Block P V) (vsw : Finset P),
      HasValidQC f st.network bw vsw → bw.view = w → bw.Extends b₀ := by
  have hinv := hr.inv
  intro w
  induction w using Nat.strong_induction_on with
  | ind w ih =>
    intro hlt bw vsw hqcw hvw
    by_cases hw1 : w = b₀.view + 1
    · have heq : bw = b₁ :=
        qc_unique_per_view hn hF hr hqcw hqc₁ (hvw.trans (hw1.trans hconsec.symm))
      subst heq
      have hval₁ := hinv.qc_carryValid hn hF hqc₁
      rw [← hlink]
      exact Block.extends_qcBlock_of_carryValid hval₁
    · have hwgt : b₁.view < bw.view := by omega
      have hpos₁ : 0 < b₁.view := by omega
      have hposw : 0 < bw.view := by omega
      rcases hqc₁ with rfl | ⟨_, _, hcard₁, hvot₁⟩
      · simp at hpos₁
      rcases hqcw with rfl | ⟨_, _, hcardw, hvotw⟩
      · simp at hposw
      -- Step 1: Quorum intersection gives an honest replica that voted for both `b₁` and `bw`.
      obtain ⟨p, hp, hhon⟩ := quorum_inter_honest hn hF hcard₁ hcardw
      have hp₁ := hvot₁ p (Finset.mem_of_mem_inter_left hp)
      have hpw := hvotw p (Finset.mem_of_mem_inter_right hp)
      -- Step 2: By lock monotonicity, `bw.qcBlock.view ≥ b₁.qcBlock.view = b₀.view`.
      have hqc_ge : b₀.view ≤ bw.qcBlock.view := by
        have hmono := hinv.vote_qc_mono p hhon b₁ bw hp₁ hpw hwgt
        rwa [hlink] at hmono
      have hvalw := (hinv.vote_valid p hhon bw hpw).2.2.1
      obtain ⟨hqc_lt, hqc_parent, _⟩ := Block.qc_valid_of_carryValid hvalw hposw
      have hbw_ext_qc : bw.Extends bw.qcBlock := Block.extends_qcBlock_of_carryValid hvalw
      -- Step 3: Either `bw.qcBlock.view = b₀.view` (unique by Lemma 1) or apply strong IH.
      by_cases hqceq : bw.qcBlock.view = b₀.view
      · have hbeq : bw.qcBlock = b₀ :=
          qc_unique_per_view hn hF hr hqc_parent hqc₀ hqceq
        rwa [← hbeq]
      · have hqclt : b₀.view < bw.qcBlock.view := by omega
        have hqcltw : bw.qcBlock.view < w := by omega
        have hparent_ext : bw.qcBlock.Extends b₀ :=
          ih bw.qcBlock.view hqcltw hqclt bw.qcBlock bw.qcVoters hqc_parent rfl
        exact Block.extends_trans hbw_ext_qc hparent_ext

/-- **Lemma 2** (`lem:no-conflict-cert`, `main.tex:1137-1140`), non-conflict form:
if a valid `QC(v + 1)` extends `QC(v)`, then no valid `QC(w)` with `w > v` conflicts with
`QC(v)`. -/
theorem no_conflicting_qc_above_consecutive (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {st : CarryState P V} (hr : CarryReachable leader f ρ F st)
    {b₀ b₁ bw : Block P V} {vs₀ vs₁ vsw : Finset P}
    (hqc₀ : HasValidQC f st.network b₀ vs₀) (hqc₁ : HasValidQC f st.network b₁ vs₁)
    (hconsec : b₁.view = b₀.view + 1) (hlink : b₁.qcBlock = b₀)
    (hqcw : HasValidQC f st.network bw vsw) (hlt : b₀.view < bw.view) :
    ¬ bw.Conflicts b₀ := by
  intro hconf
  exact hconf.1 (qc_extends_of_consecutive_qc hn hF hr hqc₀ hqc₁ hconsec hlink
    bw.view hlt bw vsw hqcw rfl)

/-- **Corollary 1** (`cor:unique-commit`, `main.tex:1155-1157`):
if honest replicas `r₁, r₂ ∉ F` commit blocks `a` and `b` respectively, then `a` and `b` do
not conflict (`a.Extends b ∨ b.Extends a`). -/
theorem committed_blocks_non_conflicting (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {st : CarryState P V} (hr : CarryReachable leader f ρ F st)
    {r₁ r₂ : P} (hr₁ : r₁ ∉ F) (hr₂ : r₂ ∉ F) {a b : Block P V}
    (ha : Committed st r₁ a) (hb : Committed st r₂ b) :
    ¬ a.Conflicts b := by
  have hinv := hr.inv
  obtain ⟨y₀, vsy₀, y₁, vsy₁, hqcy₀, hqcy₁, hconsec_y, hlink_y, hy_ext_a⟩ :=
    hinv.committed_sound r₁ hr₁ a ha
  obtain ⟨z₀, vsz₀, z₁, vsz₁, hqcz₀, hqcz₁, hconsec_z, hlink_z, hz_ext_b⟩ :=
    hinv.committed_sound r₂ hr₂ b hb
  intro hconf
  rcases lt_trichotomy y₀.view z₀.view with hlt | heq | hgt
  · have hz_ext_y : z₀.Extends y₀ :=
      qc_extends_of_consecutive_qc hn hF hr hqcy₀ hqcy₁ hconsec_y hlink_y
        z₀.view hlt z₀ vsz₀ hqcz₀ rfl
    have hz_ext_a : z₀.Extends a := Block.extends_trans hz_ext_y hy_ext_a
    rcases Block.extends_linear_of_common hz_ext_a hz_ext_b with hab | hba
    · exact hconf.1 hab
    · exact hconf.2 hba
  · have hyz : y₀ = z₀ := qc_unique_per_view hn hF hr hqcy₀ hqcz₀ heq
    subst hyz
    rcases Block.extends_linear_of_common hy_ext_a hz_ext_b with hab | hba
    · exact hconf.1 hab
    · exact hconf.2 hba
  · have hy_ext_z : y₀.Extends z₀ :=
      qc_extends_of_consecutive_qc hn hF hr hqcz₀ hqcz₁ hconsec_z hlink_z
        y₀.view hgt y₀ vsy₀ hqcy₀ rfl
    have hy_ext_b : y₀.Extends b := Block.extends_trans hy_ext_z hz_ext_b
    rcases Block.extends_linear_of_common hy_ext_a hy_ext_b with hab | hba
    · exact hconf.1 hab
    · exact hconf.2 hba

/-- **Theorem 2** (Consensus Safety, `main.tex:1168-1171`):
in a system with `n ≥ 3f + 1` replicas (`|F| ≤ f`), if two honest replicas `r₁` and `r₂` commit
blocks `a` and `b` at the same ledger position `k` (`a.height = k` and `b.height = k`), then
`a = b`. -/
theorem consensus_safety (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {st : CarryState P V} (hr : CarryReachable leader f ρ F st)
    {r₁ r₂ : P} (hr₁ : r₁ ∉ F) (hr₂ : r₂ ∉ F) {k : ℕ} {a b : Block P V}
    (ha : CommittedAt st r₁ k a) (hb : CommittedAt st r₂ k b) :
    a = b := by
  have hnc := committed_blocks_non_conflicting hn hF hr hr₁ hr₂ ha.1 hb.1
  exact Block.eq_of_not_conflicts_of_height_eq hnc (ha.2.trans hb.2.symm)

/-- **Theorem 2** (Consensus Safety, chain-index formulation):
if honest replicas `r₁` and `r₂` commit blocks `c₁` and `c₂` whose ledger chains `c₁.chain`
and `c₂.chain` contain blocks `a` and `b` at the same position `k`, then `a = b`. -/
theorem consensus_safety_chain (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    {st : CarryState P V} (hr : CarryReachable leader f ρ F st)
    {r₁ r₂ : P} (hr₁ : r₁ ∉ F) (hr₂ : r₂ ∉ F) {k : ℕ} {c₁ c₂ a b : Block P V}
    (hc₁ : Committed st r₁ c₁) (hc₂ : Committed st r₂ c₂)
    (ha : c₁.chain[k]? = some a) (hb : c₂.chain[k]? = some b) :
    a = b := by
  obtain ⟨hext₁, hh₁⟩ := Block.extends_and_height_of_chain_getElem? ha
  obtain ⟨hext₂, hh₂⟩ := Block.extends_and_height_of_chain_getElem? hb
  have hnc_c := committed_blocks_non_conflicting hn hF hr hr₁ hr₂ hc₁ hc₂
  have hcomp : c₁.Extends c₂ ∨ c₂.Extends c₁ := by
    by_contra h
    push Not at h
    exact hnc_c h
  have hnc_ab : ¬ a.Conflicts b := by
    intro hconf
    rcases hcomp with h12 | h21
    · rcases Block.extends_linear_of_common hext₁ (Block.extends_trans h12 hext₂) with h | h
      · exact hconf.1 h
      · exact hconf.2 h
    · rcases Block.extends_linear_of_common (Block.extends_trans h21 hext₁) hext₂ with h | h
      · exact hconf.1 h
      · exact hconf.2 h
  exact Block.eq_of_not_conflicts_of_height_eq hnc_ab (hh₁.trans hh₂.symm)

/-- **Theorem 2** (Consensus Safety across views of any `ViewTrace`):
even if honest replicas `r₁` and `r₂` commit blocks `a` and `b` at position `k` in different
views `v₁` and `v₂` of a `ViewTrace`, `a = b`. -/
theorem consensus_safety_trace (hn : 3 * f + 1 ≤ Fintype.card P) (hF : F.card ≤ f)
    (tr : ViewTrace V leader f ρ F)
    {v₁ v₂ : ℕ} {r₁ r₂ : P} (hr₁ : r₁ ∉ F) (hr₂ : r₂ ∉ F) {k : ℕ} {a b : Block P V}
    (ha : CommittedAt (tr.state v₁) r₁ k a) (hb : CommittedAt (tr.state v₂) r₂ k b) :
    a = b := by
  have hmono : ∀ u w, u ≤ w → ∀ i,
      ((tr.state u).replicas i).committed ⊆ ((tr.state w).replicas i).committed := by
    intro u w hle i
    induction hle with
    | refl => exact Set.Subset.rfl
    | @step m _ ih => exact ih.trans (tr.committed_mono m i)
  have hmax₁ : CommittedAt (tr.state (max v₁ v₂)) r₁ k a :=
    ⟨hmono v₁ (max v₁ v₂) (le_max_left _ _) r₁ ha.1, ha.2⟩
  have hmax₂ : CommittedAt (tr.state (max v₁ v₂)) r₂ k b :=
    ⟨hmono v₂ (max v₁ v₂) (le_max_right _ _) r₂ hb.1, hb.2⟩
  exact consensus_safety hn hF (tr.reachable (max v₁ v₂)) hr₁ hr₂ hmax₁ hmax₂

end Safety

end Papers.arxiv_2508_12173
