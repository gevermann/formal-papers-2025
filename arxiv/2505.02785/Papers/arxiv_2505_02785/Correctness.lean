module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom-Lukas Breitkopf, Julien Dallot, Antoine
   El-Hayek, Stefan Schmid, "Brief Announcement: Minimizing Energy Solves Relative Majority with
   a Cubic Number of States in Population Protocols", arXiv:2505.02785,
   https://arxiv.org/abs/2505.02785. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02785.Stabilization

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.FinCases

/-!
# Claim 1, Stabilized Configuration (Lemma 3), and Correctness (Theorem 2)

This module formalizes Claim `claim:notininterval`, Lemma `lem:majowins`, and Theorem
`theorem:correctness` from Breitkopf, Dallot, El-Hayek, and Schmid (`arXiv:2505.02785`,
Section 3, `main.tex:292-381`), together with:

* `Papers.arxiv_2505_02785.claim_notininterval_mod_m_counterexample`: a compiling counterexample
  to the literal modulus `m = |G_{r+1}| - 1` printed in Claim `claim:notininterval`
  (`main.tex:333`), confirming that the intended modulus is the number of colors `k` (repaired in
  `Papers.arxiv_2505_02785.claim_notininterval`).
* `Papers.arxiv_2505_02785.circles_correctness_nonvacuous`: a concrete non-degenerate witness
  (`k = 3`, `n = 4`, round-robin weakly fair schedule) demonstrating joint satisfiability of the
  hypotheses of Theorem `theorem:correctness`.

## Main definitions

* `Papers.arxiv_2505_02785.residualBrakets`: the residual subconfiguration
  `C[r+1] = C \ ⋃_{p=1..r} f(G_p)` (`main.tex:309`).

## Main results

* `Papers.arxiv_2505_02785.claim_notininterval`: repaired Claim 1 (`main.tex:332-340`): for
  `⟨g_l|j⟩` and `⟨i|g_{l+1}⟩` in `C[r+1]`, `i, j ∉ (g_l, g_{l+1})_k`.
* `Papers.arxiv_2505_02785.claim_notininterval_mod_m_counterexample`: counterexample showing
  that replacing modulus `k` by `m = |G_{r+1}| - 1` fails on a 1-step reachable configuration.
* `Papers.arxiv_2505_02785.stabilized_brakets_eq_circle_union`: Lemma 3 (`main.tex:292-369`,
  `lem:majowins`): after stabilization under a weakly fair scheduler, `C = ⋃_{p=1..q} f(G_p)`.
* `Papers.arxiv_2505_02785.circles_correctness`: Theorem 2 (`main.tex:371-381`,
  `theorem:correctness`): under a unique relative majority color `μ` and a weakly fair scheduler,
  all agents eventually output `μ` forever.
-/

public section

namespace Papers.arxiv_2505_02785

/-! ### Residual Subconfiguration `C[r+1]` (`main.tex:309`) -/

/-- The residual multiset of bra-kets `C[r+1] = C \ ⋃_{p=1..r} f(G_p)` (`main.tex:309`). -/
def residualBrakets {k : ℕ} (M : Multiset (Fin k)) (C : Multiset (Braket k)) (r : ℕ) :
    Multiset (Braket k) :=
  C - circleBraketPrefix M r

private theorem multiset_add_le_iff_le_sub {α : Type*} [DecidableEq α] {a b c : Multiset α}
    (hac : a ≤ c) : a + b ≤ c ↔ b ≤ c - a := by
  rw [Multiset.le_iff_count, Multiset.le_iff_count]
  have hle := Multiset.le_iff_count.mp hac
  constructor
  · intro h x
    have hx := h x
    have hax := hle x
    rw [Multiset.count_add] at hx
    rw [Multiset.count_sub]
    omega
  · intro h x
    have hx := h x
    have hax := hle x
    rw [Multiset.count_sub] at hx
    rw [Multiset.count_add]
    omega

private theorem count_map_bra_residualBrakets {k : ℕ} {M : Multiset (Fin k)}
    {C : Multiset (Braket k)} {r : ℕ} (hr : r ≤ (greedyIndependentSets M).length)
    (hpref : circleBraketPrefix M r ≤ C) (hbra : C.map Braket.bra = M) (c : Fin k) :
    ((residualBrakets M C r).map Braket.bra).count c = M.count c - min r (M.count c) := by
  have hadd : circleBraketPrefix M r + residualBrakets M C r = C :=
    add_tsub_cancel_of_le hpref
  have hmap : (circleBraketPrefix M r).map Braket.bra + (residualBrakets M C r).map Braket.bra =
      M := by
    rw [← Multiset.map_add, hadd, hbra]
  have hcnt := congrArg (Multiset.count c) hmap
  rw [Multiset.count_add, count_map_bra_circleBraketPrefix M r hr c] at hcnt
  omega

private theorem count_map_ket_residualBrakets {k : ℕ} {M : Multiset (Fin k)}
    {C : Multiset (Braket k)} {r : ℕ} (hr : r ≤ (greedyIndependentSets M).length)
    (hpref : circleBraketPrefix M r ≤ C) (hket : C.map Braket.ket = M) (c : Fin k) :
    ((residualBrakets M C r).map Braket.ket).count c = M.count c - min r (M.count c) := by
  have hadd : circleBraketPrefix M r + residualBrakets M C r = C :=
    add_tsub_cancel_of_le hpref
  have hmap : (circleBraketPrefix M r).map Braket.ket + (residualBrakets M C r).map Braket.ket =
      M := by
    rw [← Multiset.map_add, hadd, hket]
  have hcnt := congrArg (Multiset.count c) hmap
  rw [Multiset.count_add, count_map_ket_circleBraketPrefix M r hr c] at hcnt
  omega

private theorem bra_mem_greedy_of_mem_residual {k : ℕ} {M : Multiset (Fin k)}
    {C : Multiset (Braket k)} {r : ℕ} (hr : r < (greedyIndependentSets M).length)
    (hpref : circleBraketPrefix M r ≤ C) (hbra : C.map Braket.bra = M)
    {bk : Braket k} (hmem : bk ∈ residualBrakets M C r) :
    bk.bra ∈ (greedyIndependentSets M)[r] := by
  rw [mem_greedyIndependentSets_iff M r hr bk.bra]
  have hpos : 0 < ((residualBrakets M C r).map Braket.bra).count bk.bra :=
    Multiset.count_pos.mpr (Multiset.mem_map_of_mem Braket.bra hmem)
  rw [count_map_bra_residualBrakets (le_of_lt hr) hpref hbra bk.bra] at hpos
  omega

private theorem ket_mem_greedy_of_mem_residual {k : ℕ} {M : Multiset (Fin k)}
    {C : Multiset (Braket k)} {r : ℕ} (hr : r < (greedyIndependentSets M).length)
    (hpref : circleBraketPrefix M r ≤ C) (hket : C.map Braket.ket = M)
    {bk : Braket k} (hmem : bk ∈ residualBrakets M C r) :
    bk.ket ∈ (greedyIndependentSets M)[r] := by
  rw [mem_greedyIndependentSets_iff M r hr bk.ket]
  have hpos : 0 < ((residualBrakets M C r).map Braket.ket).count bk.ket :=
    Multiset.count_pos.mpr (Multiset.mem_map_of_mem Braket.ket hmem)
  rw [count_map_ket_residualBrakets (le_of_lt hr) hpref hket bk.ket] at hpos
  omega

private theorem exists_ket_in_residual {k : ℕ} {M : Multiset (Fin k)}
    {C : Multiset (Braket k)} {r : ℕ} (hr : r < (greedyIndependentSets M).length)
    (hpref : circleBraketPrefix M r ≤ C) (hbra : C.map Braket.bra = M)
    {c : Fin k} (hc : c ∈ (greedyIndependentSets M)[r]) :
    ∃ j : Fin k, (⟨c, j⟩ : Braket k) ∈ residualBrakets M C r := by
  have hle : r + 1 ≤ M.count c := (mem_greedyIndependentSets_iff M r hr c).mp hc
  have hpos : 0 < ((residualBrakets M C r).map Braket.bra).count c := by
    rw [count_map_bra_residualBrakets (le_of_lt hr) hpref hbra c]
    omega
  have hmem := Multiset.count_pos.mp hpos
  obtain ⟨bk, hbk, hbra_eq⟩ := Multiset.mem_map.mp hmem
  exact ⟨bk.ket, by rcases bk with ⟨b, j⟩; dsimp only at hbra_eq; subst hbra_eq; exact hbk⟩

private theorem exists_bra_in_residual {k : ℕ} {M : Multiset (Fin k)}
    {C : Multiset (Braket k)} {r : ℕ} (hr : r < (greedyIndependentSets M).length)
    (hpref : circleBraketPrefix M r ≤ C) (hket : C.map Braket.ket = M)
    {c : Fin k} (hc : c ∈ (greedyIndependentSets M)[r]) :
    ∃ i : Fin k, (⟨i, c⟩ : Braket k) ∈ residualBrakets M C r := by
  have hle : r + 1 ≤ M.count c := (mem_greedyIndependentSets_iff M r hr c).mp hc
  have hpos : 0 < ((residualBrakets M C r).map Braket.ket).count c := by
    rw [count_map_ket_residualBrakets (le_of_lt hr) hpref hket c]
    omega
  have hmem := Multiset.count_pos.mp hpos
  obtain ⟨bk, hbk, hket_eq⟩ := Multiset.mem_map.mp hmem
  exact ⟨bk.bra, by rcases bk with ⟨i, b⟩; dsimp only at hket_eq; subst hket_eq; exact hbk⟩

/-! ### Claim 1 (Repaired Modulus `k`) and Counterexample to Modulus `m` (`main.tex:332-340`) -/

/-- **Claim 1 (Repaired)** (`main.tex:332-340`, `claim:notininterval`):
For a greedy independent set `G = G_{r+1}` of size at least `2`, a circle bra-ket
`⟨g_l|g_{l+1}⟩ ∈ f(G)`, and residual bra-kets `⟨g_l|j⟩, ⟨i|g_{l+1}⟩ ∈ C[r+1]`, neither `i` nor
`j` lies in the open modulo-`k` range `(g_l, g_{l+1})_k`.

Note: `main.tex:333` prints the subscript `m = |G_{r+1}| - 1` instead of the number of colors `k`;
see `claim_notininterval_mod_m_counterexample` below and `README.md` (`## Formalization Notes`). -/
theorem claim_notininterval {k : ℕ} {M : Multiset (Fin k)} {C : Multiset (Braket k)}
    {r : ℕ} (hr : r < (greedyIndependentSets M).length)
    (hcard : 2 ≤ ((greedyIndependentSets M)[r]).card)
    (hpref : circleBraketPrefix M r ≤ C)
    (hbra : C.map Braket.bra = M) (hket : C.map Braket.ket = M)
    {bk : Braket k} (hbk : bk ∈ circleBraketSet (greedyIndependentSets M)[r])
    {i j : Fin k}
    (hj : (⟨bk.bra, j⟩ : Braket k) ∈ residualBrakets M C r)
    (hi : (⟨i, bk.ket⟩ : Braket k) ∈ residualBrakets M C r) :
    i.val ∉ modOpenRange bk.bra.val bk.ket.val k ∧
      j.val ∉ modOpenRange bk.bra.val bk.ket.val k := by
  have hiG : i ∈ (greedyIndependentSets M)[r] :=
    bra_mem_greedy_of_mem_residual hr hpref hbra hi
  have hjG : j ∈ (greedyIndependentSets M)[r] :=
    ket_mem_greedy_of_mem_residual hr hpref hket hj
  have hgap := (circleBraketSet_gap_free hcard hbk).2.2.2
  exact ⟨hgap i hiG, hgap j hjG⟩

/-- Counterexample schedule for `claim_notininterval_mod_m_counterexample`: interacts agents `0`
and `2` at step `0`. -/
def counterexampleSchedule : Schedule (Fin 4) :=
  ⟨fun _ ↦ ⟨0, 2, by decide⟩⟩

/-- Counterexample input colors `![0, 2, 4, 6]` in `Fin 7` for
`claim_notininterval_mod_m_counterexample`. -/
def counterexampleInit : Fin 4 → Fin 7
  | ⟨0, _⟩ => ⟨0, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨4, by decide⟩
  | ⟨3, _⟩ => ⟨6, by decide⟩

/-- **Counterexample to the literal subscript `m` in Claim 1 (`main.tex:333`)**:
For `k = 7` colors and `4` agents initialized with colors `{0, 2, 4, 6}`, after `1` step of
`Circles` (pairing agents with colors `0` and `4`), all standing and local hypotheses of Claim 1
hold for `r = 0` (`G_1 = {0, 2, 4, 6}`, `m = |G_1| - 1 = 3`, `⟨g_1|g_2⟩ = ⟨2|4⟩ ∉ C[1]`,
`⟨2|2⟩ ∈ C[1]`, `⟨0|4⟩ ∈ C[1]`), yet `i = 0 ∈ (2, 4)_3 = {0}`. -/
theorem claim_notininterval_mod_m_counterexample :
    let M := inputColors counterexampleInit
    let C := braketConfiguration
      ((circlesProtocol 7).run counterexampleInit counterexampleSchedule 1)
    ∃ (hr : 0 < (greedyIndependentSets M).length),
      let G := (greedyIndependentSets M)[0]
      let m := G.card - 1
      2 ≤ G.card ∧
      circleBraketPrefix M 0 ≤ C ∧
      C.map Braket.bra = M ∧
      C.map Braket.ket = M ∧
      (⟨⟨2, by decide⟩, ⟨4, by decide⟩⟩ : Braket 7) ∈ circleBraketSet G ∧
      (⟨⟨2, by decide⟩, ⟨4, by decide⟩⟩ : Braket 7) ∉ residualBrakets M C 0 ∧
      (⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩ : Braket 7) ∈ residualBrakets M C 0 ∧
      (⟨⟨0, by decide⟩, ⟨4, by decide⟩⟩ : Braket 7) ∈ residualBrakets M C 0 ∧
      (0 : ℕ) ∈ modOpenRange 2 4 m := by
  set M := inputColors counterexampleInit
  set C := braketConfiguration ((circlesProtocol 7).run counterexampleInit counterexampleSchedule 1)
  have hM : M = {⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩} := by
    rw [show M = Finset.univ.val.map counterexampleInit from inputColors_eq_map counterexampleInit]
    decide
  have hG0 : ({⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩} :
      Finset (Fin 7)).sort (· ≤ ·) =
      [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩] := by
    have hnd : ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩] :
        List (Fin 7)).Pairwise (· ≤ ·) := by decide
    have hperm : (({⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩} :
        Finset (Fin 7)).sort (· ≤ ·)).Perm
        [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩] := by
      rw [← Multiset.coe_eq_coe, Finset.sort_eq]
      decide
    exact List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (Finset.pairwise_sort _ _) hnd hperm
  have hGlist : greedyIndependentSets M =
      [({⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩} : Finset (Fin 7))] := by
    have hMne : M ≠ 0 := by rw [hM]; decide
    rw [greedyIndependentSets_of_ne_zero hMne]
    have hsub : M - M.toFinset.val = 0 := by rw [hM]; decide
    rw [hsub, greedyIndependentSets_zero]
    congr 1
    rw [hM]
    decide
  have hr : 0 < (greedyIndependentSets M).length := by
    rw [hGlist]
    simp
  have hswap0 : shouldSwapBraket
      (((circlesProtocol 7).run counterexampleInit counterexampleSchedule 0)
        ⟨0, by decide⟩).braket
      (((circlesProtocol 7).run counterexampleInit counterexampleSchedule 0)
        ⟨2, by decide⟩).braket := by
    simp only [PopulationProtocol.run_zero, circlesProtocol_input, CirclesState.braket_mk,
      counterexampleInit]
    exact shouldSwapBraket_diag_of_ne (by decide)
  have hstep1 := circlesTransition_brakets
    (((circlesProtocol 7).run counterexampleInit counterexampleSchedule 0) ⟨0, by decide⟩)
    (((circlesProtocol 7).run counterexampleInit counterexampleSchedule 0) ⟨2, by decide⟩)
  rw [stepOneBrakets_of_shouldSwap hswap0] at hstep1
  have hagent0 : (((circlesProtocol 7).run counterexampleInit counterexampleSchedule 1)
      ⟨0, by decide⟩).braket = ⟨⟨0, by decide⟩, ⟨4, by decide⟩⟩ := by
    rw [PopulationProtocol.run_succ]
    have hinit : (counterexampleSchedule 0).initiator = ⟨0, by decide⟩ := rfl
    have hresp : (counterexampleSchedule 0).responder = ⟨2, by decide⟩ := rfl
    rw [← hinit, PopulationProtocol.step_initiator, circlesProtocol_transition, hinit, hresp]
    have h1 := congrArg Prod.fst hstep1
    simpa [PopulationProtocol.run_zero, circlesProtocol_input, counterexampleInit] using h1
  have hagent2 : (((circlesProtocol 7).run counterexampleInit counterexampleSchedule 1)
      ⟨2, by decide⟩).braket = ⟨⟨4, by decide⟩, ⟨0, by decide⟩⟩ := by
    rw [PopulationProtocol.run_succ]
    have hinit : (counterexampleSchedule 0).initiator = ⟨0, by decide⟩ := rfl
    have hresp : (counterexampleSchedule 0).responder = ⟨2, by decide⟩ := rfl
    rw [← hresp, PopulationProtocol.step_responder, circlesProtocol_transition, hinit, hresp]
    have h2 := congrArg Prod.snd hstep1
    simpa [PopulationProtocol.run_zero, circlesProtocol_input, counterexampleInit] using h2
  have hagent1 : (((circlesProtocol 7).run counterexampleInit counterexampleSchedule 1)
      ⟨1, by decide⟩).braket = ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩ := by
    rw [PopulationProtocol.run_succ,
      PopulationProtocol.step_of_ne _ _ _ (by decide) (by decide)]
    simp [counterexampleInit]
  have hagent3 : (((circlesProtocol 7).run counterexampleInit counterexampleSchedule 1)
      ⟨3, by decide⟩).braket = ⟨⟨6, by decide⟩, ⟨6, by decide⟩⟩ := by
    rw [PopulationProtocol.run_succ,
      PopulationProtocol.step_of_ne _ _ _ (by decide) (by decide)]
    simp [counterexampleInit]
  refine ⟨hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hGlist]
  · rw [circleBraketPrefix_zero]
    exact Multiset.zero_le C
  · exact map_bra_braketConfiguration counterexampleInit counterexampleSchedule 1
  · exact map_ket_braketConfiguration counterexampleInit counterexampleSchedule 1
  · have hG : (greedyIndependentSets M)[0] =
        ({⟨0, by decide⟩, ⟨2, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩} : Finset (Fin 7)) := by
      simp [hGlist]
    rw [hG, mem_circleBraketSet_iff]
    refine ⟨⟨1, by rw [hG0]; decide⟩, ?_⟩
    simp only [hG0]
    rfl
  · have hres : residualBrakets M C 0 = C := by
      simp [residualBrakets]
    rw [hres]
    intro hmem
    obtain ⟨a, ha⟩ := mem_braketConfiguration_iff.mp hmem
    fin_cases a
    · rw [hagent0] at ha
      have hbra' := congrArg Braket.bra ha
      exact (by decide : (⟨0, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩) hbra'
    · rw [hagent1] at ha
      have hket' := congrArg Braket.ket ha
      exact (by decide : (⟨2, by decide⟩ : Fin 7) ≠ ⟨4, by decide⟩) hket'
    · rw [hagent2] at ha
      have hbra' := congrArg Braket.bra ha
      exact (by decide : (⟨4, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩) hbra'
    · rw [hagent3] at ha
      have hbra' := congrArg Braket.bra ha
      exact (by decide : (⟨6, by decide⟩ : Fin 7) ≠ ⟨2, by decide⟩) hbra'
  · have hres : residualBrakets M C 0 = C := by
      simp [residualBrakets]
    rw [hres]
    exact mem_braketConfiguration_iff.mpr ⟨⟨1, by decide⟩, hagent1⟩
  · have hres : residualBrakets M C 0 = C := by
      simp [residualBrakets]
    rw [hres]
    exact mem_braketConfiguration_iff.mpr ⟨⟨0, by decide⟩, hagent0⟩
  · have hm : ((greedyIndependentSets M)[0]).card - 1 = 3 := by
      simp [hGlist]
    rw [hm, mem_modOpenRange_iff]
    refine ⟨by decide, 1, by decide, ?_, by decide⟩
    rw [modDist_of_ne_zero (by decide)]
    decide

/-! ### Weight Decrease from Claim 1 (`main.tex:341-361`) -/

private theorem fin_sub_eq_implies_eq {k : ℕ} {x a b : Fin k}
    (h : (a - x).val = (b - x).val) : a = b := by
  have hx := x.isLt; have ha := a.isLt; have hb := b.isLt
  apply Fin.ext
  by_cases hxa : x ≤ a <;> by_cases hxb : x ≤ b
  · rw [fin_val_sub_of_le hxa, fin_val_sub_of_le hxb] at h
    have : x.val ≤ a.val := hxa; have : x.val ≤ b.val := hxb; omega
  · have hbx : b < x := lt_of_not_ge hxb
    rw [fin_val_sub_of_le hxa, fin_val_sub_of_gt hbx] at h
    have : x.val ≤ a.val := hxa; have : b.val < x.val := hbx; omega
  · have hax : a < x := lt_of_not_ge hxa
    rw [fin_val_sub_of_gt hax, fin_val_sub_of_le hxb] at h
    have : a.val < x.val := hax; have : x.val ≤ b.val := hxb; omega
  · have hax : a < x := lt_of_not_ge hxa; have hbx : b < x := lt_of_not_ge hxb
    rw [fin_val_sub_of_gt hax, fin_val_sub_of_gt hbx] at h
    have : a.val < x.val := hax; have : b.val < x.val := hbx; omega

/-- Weight-decrease inequality (`main.tex:341-361`): if `g₁ ≠ g₂`, `i ≠ g₁`, `j ≠ g₂`, and
`i, j ∉ (g₁, g₂)_k`, then exchanging kets between `⟨g₁|j⟩` and `⟨i|g₂⟩` strictly decreases their
minimum weight. -/
theorem shouldSwapBraket_of_not_mem_modOpenRange {k : ℕ} {g₁ g₂ i j : Fin k}
    (hg : g₁ ≠ g₂) (hi_ne : i ≠ g₁) (hj_ne : j ≠ g₂)
    (hi : i.val ∉ modOpenRange g₁.val g₂.val k)
    (hj : j.val ∉ modOpenRange g₁.val g₂.val k) :
    shouldSwapBraket ⟨g₁, j⟩ ⟨i, g₂⟩ := by
  rw [shouldSwapBraket_iff]
  have hw_i : braketWeight ⟨g₁, g₂⟩ < braketWeight ⟨i, g₂⟩ := by
    by_cases hig₂ : i = g₂
    · subst hig₂
      rw [braketWeight_diag]
      exact (braketWeight_lt_iff ⟨g₁, i⟩).mpr hg
    · rw [braketWeight_of_ne hg, braketWeight_of_ne hig₂]
      have ha_pos : 0 < (i - g₁).val := by
        simpa [braketWeight_of_ne hi_ne.symm] using braketWeight_pos ⟨g₁, i⟩
      have hb_pos : 0 < (g₂ - i).val := by
        simpa [braketWeight_of_ne hig₂] using braketWeight_pos ⟨i, g₂⟩
      have hnot : ¬ (0 < (i - g₁).val ∧ (i - g₁).val < (g₂ - g₁).val) :=
        mt (mem_modOpenRange_fin_iff g₁ g₂ i).mpr hi
      have hne_ad : (i - g₁).val ≠ (g₂ - g₁).val := fun h ↦ hig₂ (fin_sub_eq_implies_eq h)
      have hda : (g₂ - g₁).val < (i - g₁).val := by omega
      have hmod_sum : ((i - g₁).val + (g₂ - i).val) % k = (g₂ - g₁).val := by
        have := g₁.isLt; have := g₂.isLt; have := i.isLt
        rw [Fin.val_sub, Fin.val_sub, Fin.val_sub]
        have h1 : ((k - g₁.val + i.val) % k + (k - i.val + g₂.val) % k) % k =
            ((k - g₁.val + i.val) + (k - i.val + g₂.val)) % k := by
          rw [← Nat.add_mod]
        rw [h1]
        have h2 : (k - g₁.val + i.val) + (k - i.val + g₂.val) = (k - g₁.val + g₂.val) + k := by
          omega
        rw [h2, Nat.add_mod_right]
      have : (i - g₁).val < k := (i - g₁).isLt
      have : (g₂ - i).val < k := (g₂ - i).isLt
      by_cases hab : (i - g₁).val + (g₂ - i).val < k
      · rw [Nat.mod_eq_of_lt hab] at hmod_sum
        omega
      · have hsub : (i - g₁).val + (g₂ - i).val = ((i - g₁).val + (g₂ - i).val - k) + k := by
          omega
        have hsub_lt : (i - g₁).val + (g₂ - i).val - k < k := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hsub_lt] at hmod_sum
        omega
  have hw_j : braketWeight ⟨g₁, g₂⟩ < braketWeight ⟨g₁, j⟩ := by
    by_cases hjg₁ : j = g₁
    · subst hjg₁
      rw [braketWeight_diag]
      exact (braketWeight_lt_iff ⟨j, g₂⟩).mpr hg
    · rw [braketWeight_of_ne hg, braketWeight_of_ne (Ne.symm hjg₁)]
      have : 0 < (j - g₁).val := by
        simpa [braketWeight_of_ne (Ne.symm hjg₁)] using braketWeight_pos ⟨g₁, j⟩
      have : ¬ (0 < (j - g₁).val ∧ (j - g₁).val < (g₂ - g₁).val) :=
        mt (mem_modOpenRange_fin_iff g₁ g₂ j).mpr hj
      have : (j - g₁).val ≠ (g₂ - g₁).val := fun h ↦ hj_ne (fin_sub_eq_implies_eq h)
      omega
  exact lt_of_le_of_lt (min_le_left _ _) (lt_min hw_j hw_i)

/-! ### Lemma 3: Stabilized Bra-ket Multiset (`main.tex:292-369`) -/

private theorem braket_const_after_stabilization {ι : Type*} [DecidableEq ι] {k : ℕ}
    {init : ι → Fin k} {σ : Schedule ι} {T : ℕ}
    (hstab : ∀ t ≥ T, ¬ ketExchangeAt init σ t) {t : ℕ} (ht : T ≤ t) (a : ι) :
    ((circlesProtocol k).run init σ t a).braket =
      ((circlesProtocol k).run init σ T a).braket := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, braket_eq_of_not_ketExchangeAt (hstab (T + d) (Nat.le_add_right T d)) a]
    exact ih (Nat.le_add_right T d)

private theorem not_shouldSwap_of_stabilized {ι : Type*} [DecidableEq ι] {k : ℕ}
    {init : ι → Fin k} {σ : Schedule ι} (hfair : WeaklyFair σ)
    {T : ℕ} (hstab : ∀ t ≥ T, ¬ ketExchangeAt init σ t)
    {a b : ι} (hab : a ≠ b) :
    ¬ shouldSwapBraket (((circlesProtocol k).run init σ T) a).braket
      (((circlesProtocol k).run init σ T) b).braket := by
  obtain ⟨t, ht, hint⟩ := hfair.exists_interaction hab T
  have hno := mt (ketExchangeAt_iff init σ t).mpr (hstab t ht)
  rw [braket_const_after_stabilization hstab ht (σ t).initiator,
    braket_const_after_stabilization hstab ht (σ t).responder] at hno
  rcases (interactsAt_iff σ a b t).mp hint with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂] at hno
    exact hno
  · rw [h₁, h₂] at hno
    exact mt (shouldSwapBraket_symm _ _).mpr hno

private theorem nodup_le_iff_subset {α : Type*} {s : Finset α} {m : Multiset α} :
    s.val ≤ m ↔ ∀ x ∈ s, x ∈ m := by
  classical
  rw [Multiset.le_iff_count]
  constructor
  · intro h x hx
    have h1 := h x
    rw [Multiset.count_eq_one_of_mem s.nodup hx] at h1
    exact Multiset.count_pos.mp (by omega)
  · intro h x
    by_cases hx : x ∈ s
    · rw [Multiset.count_eq_one_of_mem s.nodup hx]
      exact Nat.succ_le_of_lt (Multiset.count_pos.mpr (h x hx))
    · rw [Multiset.count_eq_zero.mpr hx]
      exact Nat.zero_le _

/-- **Lemma 3** (`main.tex:292-369`, `lem:majowins`):
After stabilization under a weakly fair scheduler, the multiset of bra-kets of the agents equals
the multiset union `⋃_{p=1..q} f(G_p)` of the circle bra-ket sets of the greedy independent sets. -/
theorem stabilized_brakets_eq_circle_union {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {init : ι → Fin k} {σ : Schedule ι} (hfair : WeaklyFair σ)
    {T : ℕ} (hstab : ∀ t ≥ T, ¬ ketExchangeAt init σ t) :
    braketConfiguration ((circlesProtocol k).run init σ T) =
      circleBraketUnion (inputColors init) := by
  set M := inputColors init
  set cfg := (circlesProtocol k).run init σ T
  set C := braketConfiguration cfg
  have hbra : C.map Braket.bra = M := map_bra_braketConfiguration init σ T
  have hket : C.map Braket.ket = M := map_ket_braketConfiguration init σ T
  have hprefix : ∀ r ≤ (greedyIndependentSets M).length, circleBraketPrefix M r ≤ C := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [circleBraketPrefix_zero]
      exact Multiset.zero_le C
    | succ r ih =>
      intro hr_succ
      have hr : r < (greedyIndependentSets M).length := Nat.lt_of_succ_le hr_succ
      have hpref : circleBraketPrefix M r ≤ C := ih (le_of_lt hr)
      rw [circleBraketPrefix_succ M hr, multiset_add_le_iff_le_sub hpref]
      change (circleBraketSet (greedyIndependentSets M)[r]).val ≤ residualBrakets M C r
      rw [nodup_le_iff_subset]
      set G := (greedyIndependentSets M)[r]
      have hneG : G.Nonempty := greedyIndependentSets_nonempty M r hr
      by_cases hcard1 : G.card = 1
      · -- Case 1: `G_{r+1}` contains only a single color `i` (`main.tex:311-315`).
        obtain ⟨i, hGeq⟩ := Finset.card_eq_one.mp hcard1
        intro bk hbk
        rw [hGeq, circleBraketSet_singleton, Finset.mem_singleton] at hbk
        subst hbk
        have hiG : i ∈ G := by rw [hGeq]; exact Finset.mem_singleton_self i
        obtain ⟨j, hjmem⟩ := exists_ket_in_residual hr hpref hbra hiG
        have hjG : j ∈ G := ket_mem_greedy_of_mem_residual hr hpref hket hjmem
        rw [hGeq, Finset.mem_singleton] at hjG
        subst hjG
        exact hjmem
      · -- Case 2: `G_{r+1}` contains at least two distinct colors (`main.tex:317-363`).
        have hcard2 : 2 ≤ G.card := by
          have := hneG.card_pos
          omega
        intro bk hbk
        by_contra hnotmem
        obtain ⟨hbraG, hketG, hbk_ne, _⟩ := circleBraketSet_gap_free hcard2 hbk
        obtain ⟨j, hjmem⟩ := exists_ket_in_residual hr hpref hbra hbraG
        obtain ⟨i, himem⟩ := exists_bra_in_residual hr hpref hket hketG
        have hj_ne : j ≠ bk.ket := by
          rintro rfl
          exact hnotmem (by rcases bk with ⟨b, k'⟩; exact hjmem)
        have hi_ne : i ≠ bk.bra := by
          rintro rfl
          exact hnotmem (by rcases bk with ⟨b, k'⟩; exact himem)
        obtain ⟨hi_range, hj_range⟩ :=
          claim_notininterval hr hcard2 hpref hbra hket hbk hjmem himem
        have hswap : shouldSwapBraket ⟨bk.bra, j⟩ ⟨i, bk.ket⟩ :=
          shouldSwapBraket_of_not_mem_modOpenRange hbk_ne hi_ne hj_ne hi_range hj_range
        have hres_le : residualBrakets M C r ≤ C := Multiset.sub_le_self _ _
        have hjC : (⟨bk.bra, j⟩ : Braket k) ∈ C := Multiset.mem_of_le hres_le hjmem
        have hiC : (⟨i, bk.ket⟩ : Braket k) ∈ C := Multiset.mem_of_le hres_le himem
        obtain ⟨a, ha⟩ := mem_braketConfiguration_iff.mp hjC
        obtain ⟨b, hb⟩ := mem_braketConfiguration_iff.mp hiC
        have hab : a ≠ b := by
          rintro rfl
          have heq : (⟨bk.bra, j⟩ : Braket k) = ⟨i, bk.ket⟩ := ha.symm.trans hb
          exact hi_ne (congrArg Braket.bra heq).symm
        have hnoswap := not_shouldSwap_of_stabilized hfair hstab hab
        rw [ha, hb] at hnoswap
        exact hnoswap hswap
  have hle : circleBraketUnion M ≤ C := by
    rw [← circleBraketPrefix_length M]
    exact hprefix (greedyIndependentSets M).length le_rfl
  have hcard : (circleBraketUnion M).card = C.card := by
    rw [card_circleBraketUnion M]
    simp [C, M]
  exact (Multiset.eq_of_le_of_card_le hle (le_of_eq hcard.symm)).symm

/-! ### Theorem 2: Correctness (`main.tex:371-381`) -/

/-- **Theorem 2 (Correctness)** (`main.tex:371-381`, `theorem:correctness`):
Assume that there exists a unique color `μ` in relative majority in the initial population.
Then in the `Circles` protocol under any weakly fair scheduler, all agents eventually output `μ`
forever. -/
theorem circles_correctness {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {init : ι → Fin k} {μ : Fin k} (hmaj : IsUniqueMajority (inputColors init) μ)
    {σ : Schedule ι} (hfair : WeaklyFair σ) :
    ∃ T : ℕ, ∀ t ≥ T, ∀ a : ι,
      (circlesProtocol k).output ((circlesProtocol k).run init σ t a) = μ := by
  obtain ⟨T₀, hstab, hconst⟩ := exists_stabilization_time init σ
  have hC : braketConfiguration ((circlesProtocol k).run init σ T₀) =
      circleBraketUnion (inputColors init) :=
    stabilized_brakets_eq_circle_union hfair hstab
  obtain ⟨hq, hlast, hno_other⟩ := majority_color hmaj
  -- Step 1: There exists an agent `a₀` holding `⟨μ|μ⟩` from time `T₀` onward.
  have hμ_mem : (⟨μ, μ⟩ : Braket k) ∈ braketConfiguration ((circlesProtocol k).run init σ T₀) := by
    rw [hC, mem_circleBraketUnion_iff]
    refine ⟨(greedyIndependentSets (inputColors init)).length - 1, by omega, ?_⟩
    rw [hlast, circleBraketSet_singleton]
    exact Finset.mem_singleton_self _
  obtain ⟨a₀, ha₀⟩ := mem_braketConfiguration_iff.mp hμ_mem
  -- Step 2: From time `T₀` onward, no agent holds `⟨j|j⟩` for `j ≠ μ`.
  have hdiag_only_μ : ∀ t ≥ T₀, ∀ b : ι,
      ((circlesProtocol k).run init σ t b).bra = ((circlesProtocol k).run init σ t b).ket →
        ((circlesProtocol k).run init σ t b).bra = μ := by
    intro t ht b hdiag
    have hbr := hconst t ht b
    have hdiag₀ : ((circlesProtocol k).run init σ T₀ b).bra =
        ((circlesProtocol k).run init σ T₀ b).ket := by
      have h1 := congrArg Braket.bra hbr
      have h2 := congrArg Braket.ket hbr
      simp only [CirclesState.braket_bra, CirclesState.braket_ket] at h1 h2
      rw [← h1, ← h2, hdiag]
    have hmem : (⟨((circlesProtocol k).run init σ T₀ b).bra,
        ((circlesProtocol k).run init σ T₀ b).bra⟩ : Braket k) ∈
        circleBraketUnion (inputColors init) := by
      rw [← hC, mem_braketConfiguration_iff]
      refine ⟨b, ?_⟩
      ext
      · simp
      · simp [hdiag₀]
    obtain ⟨p, hp, hmemG⟩ := mem_circleBraketUnion_iff.mp hmem
    have hGeq := (mem_circleBraketSet_diag_iff _ _).mp hmemG
    have hbra_eq : ((circlesProtocol k).run init σ T₀ b).bra = μ := by
      by_contra hne
      exact hno_other _ hne p hp hGeq
    have h1 := congrArg Braket.bra hbr
    simp only [CirclesState.braket_bra] at h1
    exact h1.trans hbra_eq
  -- Step 3: Once an agent outputs `μ` at any time `t ≥ T₀`, it outputs `μ` forever after.
  have hpersist : ∀ t ≥ T₀, ∀ b : ι,
      ((circlesProtocol k).run init σ t b).out = μ →
        ∀ s ≥ t, ((circlesProtocol k).run init σ s b).out = μ := by
    intro t ht b hout s hs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
    induction d with
    | zero => simpa using hout
    | succ d ih =>
      have hprev := ih (Nat.le_add_right t d)
      have hge : T₀ ≤ t + d := le_trans ht (Nat.le_add_right t d)
      rw [← Nat.add_assoc, PopulationProtocol.run_succ]
      set cfg := (circlesProtocol k).run init σ (t + d)
      set e := σ (t + d)
      have hno : ¬ shouldSwapBraket (cfg e.initiator).braket (cfg e.responder).braket :=
        mt (ketExchangeAt_iff init σ (t + d)).mpr (hstab (t + d) hge)
      have hpres := circlesTransition_out_preserved hno
        (hdiag_only_μ (t + d) hge e.initiator) (hdiag_only_μ (t + d) hge e.responder)
      by_cases hb₁ : b = e.initiator
      · subst hb₁
        rw [PopulationProtocol.step_initiator, circlesProtocol_transition]
        exact hpres.1 hprev
      · by_cases hb₂ : b = e.responder
        · subst hb₂
          rw [PopulationProtocol.step_responder, circlesProtocol_transition]
          exact hpres.2 hprev
        · rw [PopulationProtocol.step_of_ne _ _ _ hb₁ hb₂]
          exact hprev
  -- Step 4: Every agent `b` outputs `μ` at some time `t_b ≥ T₀`.
  have heach : ∀ b : ι, ∃ t ≥ T₀, ((circlesProtocol k).run init σ t b).out = μ := by
    intro b
    by_cases hba : b = a₀
    · rw [hba]
      refine ⟨T₀, le_rfl, ?_⟩
      have hbra : ((circlesProtocol k).run init σ T₀ a₀).bra = μ := by
        simpa using congrArg Braket.bra ha₀
      have hket : ((circlesProtocol k).run init σ T₀ a₀).ket = μ := by
        simpa using congrArg Braket.ket ha₀
      rw [diag_out_invariant init σ T₀ a₀ (hbra.trans hket.symm), hbra]
    · obtain ⟨t, ht, hint⟩ := hfair.exists_interaction (Ne.symm hba) T₀
      refine ⟨t + 1, le_trans ht (Nat.le_succ t), ?_⟩
      rw [PopulationProtocol.run_succ]
      set cfg := (circlesProtocol k).run init σ t
      set e := σ t
      have hno : ¬ shouldSwapBraket (cfg e.initiator).braket (cfg e.responder).braket :=
        mt (ketExchangeAt_iff init σ t).mpr (hstab t ht)
      have ha₀t : (cfg a₀).braket = ⟨μ, μ⟩ := (hconst t ht a₀).trans ha₀
      have hbra₀ : (cfg a₀).bra = μ := by simpa using congrArg Braket.bra ha₀t
      have hket₀ : (cfg a₀).ket = μ := by simpa using congrArg Braket.ket ha₀t
      have hdiag₀ : (cfg a₀).bra = (cfg a₀).ket := hbra₀.trans hket₀.symm
      rcases (interactsAt_iff σ a₀ b t).mp hint with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have hstep := PopulationProtocol.step_responder (circlesProtocol k) cfg e
        rw [h₂, circlesProtocol_transition] at hstep
        rw [hstep]
        have hout := (circlesTransition_out_of_diag_fst hno (h₁.symm ▸ hdiag₀)).2
        rw [h₂] at hout
        rw [hout, h₁, hbra₀]
      · have hstep := PopulationProtocol.step_initiator (circlesProtocol k) cfg e
        rw [h₁, circlesProtocol_transition] at hstep
        rw [hstep]
        have hout := (circlesTransition_out_of_diag_snd hno (h₂.symm ▸ hdiag₀)).1
        rw [h₁] at hout
        rw [hout, h₂, hbra₀]
  choose timeOf htime_ge htime_out using heach
  refine ⟨Finset.univ.sup timeOf, fun t ht b ↦ ?_⟩
  have hle : timeOf b ≤ t := le_trans (Finset.le_sup (f := timeOf) (Finset.mem_univ b)) ht
  simp only [circlesProtocol_output]
  exact hpersist (timeOf b) (htime_ge b) b (htime_out b) t hle

/-! ### Intended-Domain Non-Vacuity Witness -/

/-- Concrete input colors `![1, 2, 1, 0]` over `3` colors and `4` agents (unique majority `1`). -/
def witnessInit : Fin 4 → Fin 3
  | ⟨0, _⟩ => ⟨1, by decide⟩
  | ⟨1, _⟩ => ⟨2, by decide⟩
  | ⟨2, _⟩ => ⟨1, by decide⟩
  | ⟨3, _⟩ => ⟨0, by decide⟩

/-- The `12` ordered pairs of distinct agents in `Fin 4`. -/
def witnessPairs : List (Interaction (Fin 4)) :=
  [ ⟨0, 1, by decide⟩, ⟨0, 2, by decide⟩, ⟨0, 3, by decide⟩,
    ⟨1, 0, by decide⟩, ⟨1, 2, by decide⟩, ⟨1, 3, by decide⟩,
    ⟨2, 0, by decide⟩, ⟨2, 1, by decide⟩, ⟨2, 3, by decide⟩,
    ⟨3, 0, by decide⟩, ⟨3, 1, by decide⟩, ⟨3, 2, by decide⟩ ]

/-- A concrete round-robin schedule on `Fin 4` cycling through all `12` ordered pairs of distinct
agents. -/
def witnessSchedule : Schedule (Fin 4) :=
  ⟨fun t ↦ witnessPairs[t % 12]'(Nat.mod_lt t (by decide))⟩

/-- `witnessInit` has unique relative majority color `1`. -/
theorem witnessInit_isUniqueMajority :
    IsUniqueMajority (inputColors witnessInit) ⟨1, by decide⟩ := by
  rw [isUniqueMajority_iff, inputColors_eq_map]
  refine ⟨by decide, fun c hc ↦ ?_⟩
  fin_cases c
  · decide
  · exact absurd rfl hc
  · decide

/-- `witnessSchedule` is weakly fair on `Fin 4`. -/
theorem witnessSchedule_weaklyFair : WeaklyFair witnessSchedule := by
  rw [weaklyFair_iff]
  intro a b hab T
  have hex : ∃ idx : Fin 12, (witnessPairs[idx.val]).initiator = a ∧
      (witnessPairs[idx.val]).responder = b := by
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact ⟨⟨0, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨1, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨2, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨3, by decide⟩, rfl, rfl⟩
    · exact absurd rfl hab
    · exact ⟨⟨4, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨5, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨6, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨7, by decide⟩, rfl, rfl⟩
    · exact absurd rfl hab
    · exact ⟨⟨8, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨9, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨10, by decide⟩, rfl, rfl⟩
    · exact ⟨⟨11, by decide⟩, rfl, rfl⟩
    · exact absurd rfl hab
  obtain ⟨idx, h₁, h₂⟩ := hex
  refine ⟨12 * (T / 12 + 1) + idx.val, by omega, (interactsAt_iff _ _ _ _).mpr (Or.inl ?_)⟩
  have hmod : (12 * (T / 12 + 1) + idx.val) % 12 = idx.val := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt idx.isLt]
  change (witnessPairs[(12 * (T / 12 + 1) + idx.val) % 12]'(Nat.mod_lt _ (by decide))).initiator =
      a ∧
    (witnessPairs[(12 * (T / 12 + 1) + idx.val) % 12]'(Nat.mod_lt _ (by decide))).responder = b
  simp only [hmod]
  exact ⟨h₁, h₂⟩

/-- Joint intended-domain non-vacuity witness for Theorem `theorem:correctness`
(`circles_correctness`) on `k = 3` colors and `n = 4` agents. -/
theorem circles_correctness_nonvacuous :
    IsUniqueMajority (inputColors witnessInit) ⟨1, by decide⟩ ∧
    WeaklyFair witnessSchedule ∧
    Fintype.card (CirclesState 3) = 27 ∧
    ∃ T : ℕ, ∀ t ≥ T, ∀ a : Fin 4,
      (circlesProtocol 3).output ((circlesProtocol 3).run witnessInit witnessSchedule t a) =
        ⟨1, by decide⟩ :=
  ⟨witnessInit_isUniqueMajority, witnessSchedule_weaklyFair,
    by rw [card_circlesState]; rfl,
    circles_correctness witnessInit_isUniqueMajority witnessSchedule_weaklyFair⟩

end Papers.arxiv_2505_02785
