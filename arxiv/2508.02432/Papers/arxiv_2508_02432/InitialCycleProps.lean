module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Liu, "Descent sets of cyclic
   permutations in types B and D", arXiv:2508.02432, https://arxiv.org/abs/2508.02432. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_02432.AlgorithmDefs

/-!
# Initial Cycle Decomposition Properties and Base/No-Swap Order Invariants

This module establishes the structural properties of the initial cycle decomposition
$\sigma = \sigma_1 \dots \sigma_m$ produced at line `\ref{line:starting}` of Algorithm 1 on
$\pi \in \mathfrak{C}_{B, n + 1}^+$, the base case of the order invariants `OrderProperties`
at iteration `j = 0`, and preservation of `OrderProperties` across an iteration with no swaps,
from Sections 3.1 and 3.2 of Kevin Liu, *Descent sets of cyclic permutations in types B and D*
(`arXiv:2508.02432`).

## Main declarations

- `Papers.«arxiv-2508.02432».isCanonicalCycleDecomp_alg1InitCycles`: canonicality of
  `alg1InitCycles n π` and concatenation identity with `singleCycleWithLastMax π`.
- `Papers.«arxiv-2508.02432».evalSigned_concatWithMax_at_pos`: evaluation formula comparing
  $\pi(x)$ and $\sigma(x)$ when $\pi$ is represented by `concatWithMax n cs`.
- `Papers.«arxiv-2508.02432».desSymmDiff_concatWithMax_cases`: descent symmetric-difference case
  analysis for canonical cycle decompositions concatenated with $n + 1$.
- `Papers.«arxiv-2508.02432».alg1InitCycles_properties`: Lemma 3.6 (`\label{lem:algstart}`).
- `Papers.«arxiv-2508.02432».not_sigma_between_of_alg1InitCycles`: Lemma 3.7
  (`\label{cor:algstart}`).
- `Papers.«arxiv-2508.02432».orderProperties_alg1InitCycles`: Lemma 3.9 (`\label{lem:basecase}`).
- `Papers.«arxiv-2508.02432».orderProperties_succ_of_no_swaps`: Lemma 3.10 (`\label{lem:no_swaps}`).

## Source correspondence

- `main.tex` (`arXiv:2508.02432`):
  - Section 3.1 (`\label{sec:algorithm_on_cycles}`), lines 409–451 (`lem:algstart`, `cor:algstart`).
  - Section 3.2 (`\label{sec:for_loop}`), lines 485–505 (`lem:basecase`, `lem:no_swaps`).
-/

public section

namespace Papers.arxiv_2508_02432

private lemma getD_ne_nil_of_isCycleDecomp {n : ℕ} {cs : List (List ℤ)}
    (hcd : IsCycleDecomp n cs) {k : ℕ} (hk : k < cs.length) :
    cs.getD k [] ≠ [] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  exact hcd.1 cs[k] (List.getElem_mem hk)

private lemma isLastPos_last_of_lt {n : ℕ} {cs : List (List ℤ)}
    (hcd : IsCycleDecomp n cs) {k : ℕ} (hk : k < cs.length) :
    IsLastPos cs (k, (cs.getD k []).length - 1) := by
  have hpos : 0 < (cs.getD k []).length :=
    List.length_pos_iff.mpr (getD_ne_nil_of_isCycleDecomp hcd hk)
  refine ⟨?_, ?_⟩
  · rw [mem_allPositions_iff]
    exact ⟨hk, by dsimp only; omega⟩
  · dsimp only; omega

private lemma cycleHead_le_of_isCycleDecomp {n : ℕ} {cs : List (List ℤ)}
    (hcd : IsCycleDecomp n cs) {k : ℕ} (hk : k < cs.length) :
    cycleHead cs k ≤ n := by
  have hpos : 0 < (cs.getD k []).length :=
    List.length_pos_iff.mpr (getD_ne_nil_of_isCycleDecomp hcd hk)
  have hp0 : (k, 0) ∈ allPositions cs := (mem_allPositions_iff cs (k, 0)).mpr ⟨hk, hpos⟩
  have hmem0 : entryAt cs (k, 0) ∈ cs.flatten := by
    rw [← map_entryAt_allPositions]; exact List.mem_map_of_mem hp0
  have hbd : (cycleHead cs k).natAbs ≤ n := (hcd.2.2.2 (entryAt cs (k, 0)) hmem0).2
  omega

private lemma evalSigned_ne_of_ne {m : ℕ} (τ : SignedPerm m) {a b : ℕ}
    (ha1 : 1 ≤ a) (ham : a ≤ m) (hb1 : 1 ≤ b) (hbm : b ≤ m) (hab : a ≠ b) :
    evalSigned τ a ≠ evalSigned τ b := by
  rw [evalSigned_of_mem ha1 ham, evalSigned_of_mem hb1 hbm]
  intro heq
  have habs := congrArg Int.natAbs heq
  simp only [SignedPerm.natAbs_signedVal] at habs
  have hfin := τ.perm.injective (Fin.ext (Nat.succ.inj habs))
  have hv : a - 1 = b - 1 := congrArg Fin.val hfin
  omega

private lemma inj_pos_of_natAbs_eq {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p₁ p₂ : ℕ × ℕ} (hp₁ : p₁ ∈ allPositions cs) (hp₂ : p₂ ∈ allPositions cs)
    (heq : (entryAt cs p₁).natAbs = (entryAt cs p₂).natAbs) : p₁ = p₂ := by
  have hnd := hcd.2.1
  rw [← map_entryAt_allPositions, List.map_map,
    List.nodup_map_iff_inj_on (nodup_allPositions cs)] at hnd
  exact hnd p₁ hp₁ p₂ hp₂ heq

/-- The initial cycle decomposition `alg1InitCycles n π` of $\pi \in \mathfrak{C}_{B, n + 1}^+$ is
canonical of size $n$, and concatenating it with $n + 1$ recovers `singleCycleWithLastMax π`. -/
theorem isCanonicalCycleDecomp_alg1InitCycles {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) :
    IsCanonicalCycleDecomp n (alg1InitCycles n π) ∧
      concatWithMax n (alg1InitCycles n π) = singleCycleWithLastMax π := by
  have hcd := isCycleDecomp_singleCycleWithLastMax hπ
  have hdrop := singleCycleWithLastMax_eq_dropLast_append hπ
  set w := (singleCycleWithLastMax π).dropLast
  have hflat : [singleCycleWithLastMax π].flatten = w ++ [(n + 1 : ℤ)] := by
    rw [List.flatten_cons, List.flatten_nil, List.append_nil]
    exact hdrop
  have hwnd : (w.map Int.natAbs).Nodup := by
    have hnd := hcd.2.1
    rw [hflat, List.map_append, List.nodup_append] at hnd
    exact hnd.1
  have hwlen : w.length = n := by
    have hlen := hcd.2.2.1
    rw [hflat, List.length_append, List.length_singleton] at hlen
    omega
  have hwbds : ∀ z ∈ w, 1 ≤ z.natAbs ∧ z.natAbs ≤ n := by
    intro z hz
    have hmem : z ∈ [singleCycleWithLastMax π].flatten := by
      rw [hflat]
      exact List.mem_append_left _ hz
    have hbd := hcd.2.2.2 z hmem
    have hne : z.natAbs ≠ n + 1 := by
      intro heq
      have hnd := hcd.2.1
      rw [hflat, List.map_append] at hnd
      obtain ⟨_, _, hdisj⟩ := List.nodup_append.mp hnd
      have habs_n1 : ((n : ℤ) + 1).natAbs = n + 1 := by omega
      have hmem_r : n + 1 ∈ [((n : ℤ) + 1)].map Int.natAbs := by
        rw [List.map_singleton, List.mem_singleton]
        exact habs_n1.symm
      exact hdisj (n + 1) (heq ▸ List.mem_map_of_mem hz) (n + 1) hmem_r rfl
    omega
  refine ⟨isCanonicalCycleDecomp_ltrMaximaSplit hwnd hwlen hwbds, ?_⟩
  rw [concatWithMax, alg1InitCycles, flatten_ltrMaximaSplit]
  exact hdrop.symm

private lemma flatten_prefix_offset (cs : List (List ℤ)) :
    ∀ p ∈ allPositions cs, ∃ idx : ℕ,
      idx < cs.flatten.length ∧
      cs.flatten.getD idx 0 = entryAt cs p ∧
      (IsNonLastPos cs p →
        idx + 1 < cs.flatten.length ∧
        cs.flatten.getD (idx + 1) 0 = entryAt cs (p.1, p.2 + 1)) ∧
      (IsLastPos cs p →
        (p.1 + 1 < cs.length →
          (∀ c ∈ cs, c ≠ []) →
          idx + 1 < cs.flatten.length ∧
          cs.flatten.getD (idx + 1) 0 = cycleHead cs (p.1 + 1)) ∧
        (p.1 + 1 = cs.length → idx + 1 = cs.flatten.length)) := by
  induction cs with
  | nil => intro p hp; simp at hp
  | cons c cs ih =>
    intro p hp
    rcases p with ⟨j, r⟩
    rcases j with _ | j
    · have hr : r < c.length := by simpa using ((mem_allPositions_iff (c :: cs) (0, r)).mp hp).2
      refine ⟨r, ?_, ?_, ?_, ?_⟩
      · simp only [List.flatten_cons, List.length_append]; omega
      · simp only [List.flatten_cons, entryAt, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, Option.getD_some]
        rw [List.getElem?_append_left hr]
      · intro hnl
        have hr1 : r + 1 < c.length := hnl.2
        refine ⟨by simp only [List.flatten_cons, List.length_append]; omega, ?_⟩
        simp only [List.flatten_cons, entryAt, List.getD_eq_getElem?_getD,
          List.getElem?_cons_zero, Option.getD_some]
        rw [List.getElem?_append_left hr1]
      · intro hlast
        have hreq : r + 1 = c.length := hlast.2
        refine ⟨fun hj hne ↦ ?_, fun hj ↦ ?_⟩
        · cases cs with
          | nil => simp at hj
          | cons c1 cs1 =>
            have hc1 : c1 ≠ [] := hne c1 (List.mem_cons_of_mem _ List.mem_cons_self)
            have hc1_pos : 0 < c1.length := List.length_pos_iff.mpr hc1
            refine ⟨by simp only [List.flatten_cons, List.length_append]; omega, ?_⟩
            simp only [List.flatten_cons, hreq, cycleHead, List.getD_eq_getElem?_getD,
              List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            rw [List.getElem?_append_right le_rfl, Nat.sub_self,
              List.getElem?_append_left hc1_pos]
        · cases cs with
          | nil => simp [hreq]
          | cons c1 cs1 => simp at hj
    · have hp' : (j, r) ∈ allPositions cs := by
        rw [mem_allPositions_iff] at hp ⊢
        simpa using hp
      obtain ⟨idx, hidx_lt, hent, hnl_ih, hlast_ih⟩ := ih (j, r) hp'
      refine ⟨c.length + idx, ?_, ?_, ?_, ?_⟩
      · simp only [List.flatten_cons, List.length_append]; omega
      · simp only [List.flatten_cons, List.getD_eq_getElem?_getD] at hent ⊢
        have hge : c.length ≤ c.length + idx := Nat.le_add_right _ _
        rw [List.getElem?_append_right hge, Nat.add_sub_cancel_left]
        simpa [entryAt, List.getD_eq_getElem?_getD] using hent
      · intro hnl
        have hnl' : IsNonLastPos cs (j, r) := ⟨hp', by simpa using hnl.2⟩
        obtain ⟨h1, h2⟩ := hnl_ih hnl'
        refine ⟨by simp only [List.flatten_cons, List.length_append]; omega, ?_⟩
        simp only [List.flatten_cons, List.getD_eq_getElem?_getD] at h2 ⊢
        have hge : c.length ≤ c.length + idx + 1 := by omega
        have hsub : c.length + idx + 1 - c.length = idx + 1 := by omega
        rw [List.getElem?_append_right hge, hsub]
        simpa [entryAt, List.getD_eq_getElem?_getD] using h2
      · intro hlast
        have hlast' : IsLastPos cs (j, r) := ⟨hp', by simpa using hlast.2⟩
        obtain ⟨hl1, hl2⟩ := hlast_ih hlast'
        refine ⟨fun hj hne ↦ ?_, fun hj ↦ ?_⟩
        · have hj' : j + 1 < cs.length := by simp only [List.length_cons] at hj; omega
          obtain ⟨h1, h2⟩ := hl1 hj' (fun d hd ↦ hne d (List.mem_cons_of_mem c hd))
          refine ⟨by simp only [List.flatten_cons, List.length_append]; omega, ?_⟩
          simp only [List.flatten_cons, List.getD_eq_getElem?_getD] at h2 ⊢
          have hge : c.length ≤ c.length + idx + 1 := by omega
          have hsub : c.length + idx + 1 - c.length = idx + 1 := by omega
          rw [List.getElem?_append_right hge, hsub]
          simpa [cycleHead, List.getD_eq_getElem?_getD] using h2
        · have hj' : j + 1 = cs.length := by simp only [List.length_cons] at hj; omega
          have h2 := hl2 hj'
          simp [h2, Nat.add_assoc]

/-- Exact evaluation formula for $\pi(x)$ vs $\sigma(x)$ on any cycle decomposition `cs`
whose concatenation with $n + 1$ represents $\pi \in \mathfrak{C}_{B, n + 1}^+$ (shared between
`lem:algstart` and `lem:alg2_concatenation`). -/
theorem evalSigned_concatWithMax_at_pos {n : ℕ} {cs : List (List ℤ)}
    (hcd : IsCycleDecomp n cs) {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    let π := cycleDecompToSignedPerm (n + 1) [concatWithMax n cs]
    let σ := cycleDecompToSignedPerm n cs
    let x := (entryAt cs p).natAbs
    (IsNonLastPos cs p → evalSigned π x = evalSigned σ x) ∧
    (IsLastPos cs p →
      evalSigned π x = if p.1 + 1 < cs.length then cycleHead cs (p.1 + 1) else (n + 1 : ℤ)) := by
  intro π σ x
  have hx_bds : 1 ≤ x ∧ x ≤ n := by
    have hmem : entryAt cs p ∈ cs.flatten := by
      rw [← map_entryAt_allPositions]
      exact List.mem_map_of_mem hp
    exact hcd.2.2.2 _ hmem
  have hcd_pi : IsCycleDecomp (n + 1) [concatWithMax n cs] := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c hc
      simp only [List.mem_singleton] at hc
      subst hc
      simp [concatWithMax]
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, concatWithMax,
        List.map_append, List.map_cons, List.map_nil, List.nodup_append, List.nodup_cons,
        List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self, true_and]
      refine ⟨hcd.2.1, fun a ha b hb hab ↦ ?_⟩
      simp only [List.mem_singleton] at hb
      rw [List.mem_map] at ha
      obtain ⟨z, hz, rfl⟩ := ha
      have := (hcd.2.2.2 z hz).2
      omega
    · simp [concatWithMax, hcd.2.2.1]
    · intro z hz
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, concatWithMax,
        List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · have := hcd.2.2.2 z hz; omega
      · exact ⟨by omega, by omega⟩
  obtain ⟨idx, hidx_lt, hent_idx, hnl_idx, hlast_idx⟩ := flatten_prefix_offset cs p hp
  have hp_pi : (0, idx) ∈ allPositions [concatWithMax n cs] := by
    simp only [mem_allPositions_iff, List.length_singleton, Nat.lt_one_iff, List.getD_cons_zero,
      concatWithMax, List.length_append, List.length_singleton, true_and]
    omega
  have hent_pi : entryAt [concatWithMax n cs] (0, idx) = entryAt cs p := by
    change (concatWithMax n cs).getD idx 0 = entryAt cs p
    rw [concatWithMax, List.getD_eq_getElem?_getD, List.getElem?_append_left hidx_lt,
      ← List.getD_eq_getElem?_getD]
    exact hent_idx
  have heval_pi : evalSigned π x = nextAtPos [concatWithMax n cs] (0, idx) := by
    have hx_pi : x ≤ n + 1 := by omega
    have h1 := evalSigned_cycleDecompToSignedPerm hcd_pi hx_bds.1 hx_pi
    have hx_eq : (entryAt [concatWithMax n cs] (0, idx)).natAbs = x := by rw [hent_pi]
    rw [h1, ← hx_eq, cycleNextVal_entryAt hcd_pi hp_pi]
  have heval_sig : evalSigned σ x = nextAtPos cs p := by
    rw [evalSigned_cycleDecompToSignedPerm hcd hx_bds.1 hx_bds.2, cycleNextVal_entryAt hcd hp]
  have hnext_pi : ∀ d, (concatWithMax n cs).getD (idx + 1) d =
      (concatWithMax n cs).getD (idx + 1) 0 := by
    intro d
    have hlt1 : idx + 1 < (concatWithMax n cs).length := by
      simp only [concatWithMax, List.length_append, List.length_singleton]; omega
    simp [List.getD_eq_getElem?_getD, hlt1]
  refine ⟨fun hnl ↦ ?_, fun hlast ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := hnl_idx hnl
    rw [heval_pi, heval_sig, nextAtPos_of_isNonLastPos hnl]
    change (concatWithMax n cs).getD (idx + 1) ((concatWithMax n cs).getD 0 0) = _
    rw [hnext_pi, concatWithMax, List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
      ← List.getD_eq_getElem?_getD]
    exact h2
  · obtain ⟨hl1, hl2⟩ := hlast_idx hlast
    rw [heval_pi]
    change (concatWithMax n cs).getD (idx + 1) ((concatWithMax n cs).getD 0 0) = _
    rw [hnext_pi]
    by_cases hj : p.1 + 1 < cs.length
    · obtain ⟨h1, h2⟩ := hl1 hj hcd.1
      rw [ite_eq_left hj, concatWithMax, List.getD_eq_getElem?_getD, List.getElem?_append_left h1,
        ← List.getD_eq_getElem?_getD]
      exact h2
    · have hjeq : p.1 + 1 = cs.length := by
        have := ((mem_allPositions_iff cs p).mp hp).1
        omega
      have hidx_eq := hl2 hjeq
      rw [ite_eq_right hj, concatWithMax, hidx_eq, List.getD_eq_getElem?_getD,
        List.getElem?_append_right le_rfl]
      simp

private lemma canonical_heads_and_bounds {n : ℕ} {cs : List (List ℤ)}
    (hcan : IsCanonicalCycleDecomp n cs) :
    ((∀ i₁ i₂, i₁ < i₂ → i₂ < cs.length → cycleHead cs i₁ < cycleHead cs i₂) ∧
      (∀ j < cs.length, ∀ r, 1 ≤ r → r < (cs.getD j []).length →
        entryAt cs (j, r) < cycleHead cs j) ∧
      (∀ j < cs.length, ∀ i ≤ j, ∀ r < (cs.getD i []).length,
        entryAt cs (i, r) ≤ cycleHead cs j)) := by
  have hinc : ∀ i₁ i₂, i₁ < i₂ → i₂ < cs.length → cycleHead cs i₁ < cycleHead cs i₂ := by
    intro i₁ i₂ h12 h2
    have hpw := List.pairwise_iff_getElem.mp hcan.2.2 i₁ i₂
      (by simp only [List.length_map]; omega) (by simp only [List.length_map]; omega) h12
    simpa [cycleHead, List.getD_eq_getElem?_getD, show i₁ < cs.length by omega, h2] using hpw
  have hwithin : ∀ j < cs.length, ∀ r, 1 ≤ r → r < (cs.getD j []).length →
      entryAt cs (j, r) < cycleHead cs j := by
    intro j hj r hr1 hr
    have hc_eq : cs.getD j [] = cs[j] := by simp [List.getD_eq_getElem?_getD, hj]
    rw [hc_eq] at hr
    have hmem_tail : cs[j][r] ∈ cs[j].tail := by
      have htail_get : cs[j].tail[r - 1]'(by simp only [List.length_tail]; omega) = cs[j][r] := by
        rw [List.getElem_tail]
        congr 1; omega
      rw [← htail_get]
      exact List.getElem_mem _
    have hlt := hcan.2.1 cs[j] (List.getElem_mem hj) cs[j][r] hmem_tail
    change (cs.getD j []).getD r 0 < (cs.getD j []).getD 0 0
    rw [hc_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr, Option.getD_some]
    exact hlt
  refine ⟨hinc, hwithin, fun j hj i hij r hr ↦ ?_⟩
  have hi_lt : i < cs.length := lt_of_le_of_lt hij hj
  have hle_i : entryAt cs (i, r) ≤ cycleHead cs i := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simp [entryAt, cycleHead]
    · exact le_of_lt (hwithin i hi_lt r (Nat.pos_of_ne_zero hr0) hr)
  rcases eq_or_lt_of_le hij with rfl | hlt_ij
  · exact hle_i
  · exact le_trans hle_i (le_of_lt (hinc i j hlt_ij hj))

private lemma mem_cycleLastAbsSet_iff_isLastPos {n : ℕ} {cs : List (List ℤ)}
    (hcd : IsCycleDecomp n cs) {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    (entryAt cs p).natAbs ∈ cycleLastAbsSet cs ↔ IsLastPos cs p := by
  constructor
  · rw [mem_cycleLastAbsSet_iff]
    rintro ⟨j, hj, hjeq⟩
    have hislast : IsLastPos cs (j, (cs.getD j []).length - 1) := isLastPos_last_of_lt hcd hj
    have hent_last :
        (entryAt cs (j, (cs.getD j []).length - 1)).natAbs = (entryAt cs p).natAbs := by
      rw [entryAt_of_isLastPos hislast, hjeq]
    have hpeq := inj_pos_of_natAbs_eq hcd hp hislast.1 hent_last.symm
    rwa [hpeq]
  · intro hlast
    rw [mem_cycleLastAbsSet_iff]
    exact ⟨p.1, ((mem_allPositions_iff cs p).mp hp).1,
      (congrArg Int.natAbs (entryAt_of_isLastPos hlast)).symm⟩

/-- Shared descent-symmetric-difference decomposition on any canonical cycle decomposition `cs`
whose concatenation with $n + 1$ represents $\pi$: used for both `lem:algstart`(c) and
`lem:alg2_concatenation`. -/
theorem desSymmDiff_concatWithMax_cases {n : ℕ} {cs : List (List ℤ)}
    (hcan : IsCanonicalCycleDecomp n cs) {x : ℕ} (hx1 : 1 ≤ x) (hxn : x ≤ n - 1)
    (hmem : x ∈ desSymmDiff (cycleDecompToSignedPerm (n + 1) [concatWithMax n cs])
      (cycleDecompToSignedPerm n cs)) :
    let π := cycleDecompToSignedPerm (n + 1) [concatWithMax n cs]
    let σ := cycleDecompToSignedPerm n cs
    let L := cycleLastAbsSet cs
    (x ∈ L ∧ x + 1 ∉ L ∧
      (∃ p₁ p₂ : ℕ × ℕ, IsLastPos cs p₁ ∧ IsNonLastPos cs p₂ ∧
        (entryAt cs p₁).natAbs = x ∧ (entryAt cs p₂).natAbs = x + 1 ∧ p₁.1 < p₂.1) ∧
      evalSigned σ x < evalSigned σ (x + 1) ∧
      evalSigned σ (x + 1) = evalSigned π (x + 1) ∧
      evalSigned π (x + 1) < evalSigned π x) ∨
    (x ∉ L ∧ x + 1 ∈ L ∧
      (∃ p₁ p₂ : ℕ × ℕ, IsLastPos cs p₁ ∧ IsNonLastPos cs p₂ ∧
        (entryAt cs p₁).natAbs = x + 1 ∧ (entryAt cs p₂).natAbs = x ∧ p₁.1 < p₂.1) ∧
      evalSigned σ (x + 1) < evalSigned σ x ∧
      evalSigned σ x = evalSigned π x ∧
      evalSigned π x < evalSigned π (x + 1)) := by
  set π := cycleDecompToSignedPerm (n + 1) [concatWithMax n cs]
  set σ := cycleDecompToSignedPerm n cs
  set L := cycleLastAbsSet cs
  have hxn_lt : x < n := by omega
  have hxn1_lt : x < n + 1 := by omega
  obtain ⟨hinc, hwithin, _⟩ := canonical_heads_and_bounds hcan
  obtain ⟨p₁, hp₁, habs₁⟩ := exists_mem_allPositions_of_mem_Icc hcan.1 hx1 (by omega)
  obtain ⟨p₂, hp₂, habs₂⟩ := exists_mem_allPositions_of_mem_Icc hcan.1 (by omega : 1 ≤ x + 1)
    (by omega : x + 1 ≤ n)
  have hf₁ := evalSigned_concatWithMax_at_pos hcan.1 hp₁
  have hf₂ := evalSigned_concatWithMax_at_pos hcan.1 hp₂
  change (IsNonLastPos cs p₁ → evalSigned π (entryAt cs p₁).natAbs =
      evalSigned σ (entryAt cs p₁).natAbs) ∧
    (IsLastPos cs p₁ → evalSigned π (entryAt cs p₁).natAbs =
      if p₁.1 + 1 < cs.length then cycleHead cs (p₁.1 + 1) else (n + 1 : ℤ)) at hf₁
  change (IsNonLastPos cs p₂ → evalSigned π (entryAt cs p₂).natAbs =
      evalSigned σ (entryAt cs p₂).natAbs) ∧
    (IsLastPos cs p₂ → evalSigned π (entryAt cs p₂).natAbs =
      if p₂.1 + 1 < cs.length then cycleHead cs (p₂.1 + 1) else (n + 1 : ℤ)) at hf₂
  rw [habs₁] at hf₁
  rw [habs₂] at hf₂
  have hdes_iff : (evalSigned π (x + 1) < evalSigned π x ↔
      ¬ evalSigned σ (x + 1) < evalSigned σ x) := by
    simpa [mem_desSymmDiff_iff, mem_descentSet_iff, hxn_lt, hxn1_lt] using hmem
  have hsig_ne : evalSigned σ x ≠ evalSigned σ (x + 1) :=
    evalSigned_ne_of_ne σ hx1 (by omega) (by omega) (by omega) (by omega)
  have hpi_ne : evalSigned π x ≠ evalSigned π (x + 1) :=
    evalSigned_ne_of_ne π hx1 (by omega) (by omega) (by omega) (by omega)
  rcases isLastPos_or_isNonLastPos hp₁ with hlast₁ | hnl₁ <;>
    rcases isLastPos_or_isNonLastPos hp₂ with hlast₂ | hnl₂
  · exfalso
    have hne_j : p₁.1 ≠ p₂.1 := by
      intro hjeq
      have h1 := hlast₁.2
      have h2 := hlast₂.2
      rw [hjeq] at h1
      have hpeq : p₁ = p₂ := Prod.ext hjeq (by omega)
      rw [hpeq, habs₂] at habs₁; omega
    have hsig₁ : evalSigned σ x = cycleHead cs p₁.1 := by
      rw [evalSigned_cycleDecompToSignedPerm hcan.1 hx1 (by omega), ← habs₁,
        cycleNextVal_entryAt hcan.1 hp₁, nextAtPos_of_isLastPos hlast₁]
    have hsig₂ : evalSigned σ (x + 1) = cycleHead cs p₂.1 := by
      rw [evalSigned_cycleDecompToSignedPerm hcan.1 (by omega) (by omega), ← habs₂,
        cycleNextVal_entryAt hcan.1 hp₂, nextAtPos_of_isLastPos hlast₂]
    have hpi₁ := hf₁.2 hlast₁
    have hpi₂ := hf₂.2 hlast₂
    have hj₁_lt : p₁.1 < cs.length := ((mem_allPositions_iff cs p₁).mp hp₁).1
    have hj₂_lt : p₂.1 < cs.length := ((mem_allPositions_iff cs p₂).mp hp₂).1
    rcases lt_or_gt_of_ne hne_j with hlt_j | hgt_j
    · have hs_lt : evalSigned σ x < evalSigned σ (x + 1) := by
        rw [hsig₁, hsig₂]; exact hinc p₁.1 p₂.1 hlt_j hj₂_lt
      have hp_lt : evalSigned π x < evalSigned π (x + 1) := by
        rw [hpi₁, hpi₂, ite_eq_left (by omega : p₁.1 + 1 < cs.length)]
        by_cases h2 : p₂.1 + 1 < cs.length
        · rw [ite_eq_left h2]; exact hinc (p₁.1 + 1) (p₂.1 + 1) (by omega) h2
        · rw [ite_eq_right h2]
          have := cycleHead_le_of_isCycleDecomp hcan.1 (by omega : p₁.1 + 1 < cs.length)
          omega
      omega
    · have hs_gt : evalSigned σ (x + 1) < evalSigned σ x := by
        rw [hsig₁, hsig₂]; exact hinc p₂.1 p₁.1 hgt_j hj₁_lt
      have hp_gt : evalSigned π (x + 1) < evalSigned π x := by
        rw [hpi₁, hpi₂, ite_eq_left (by omega : p₂.1 + 1 < cs.length)]
        by_cases h1 : p₁.1 + 1 < cs.length
        · rw [ite_eq_left h1]; exact hinc (p₂.1 + 1) (p₁.1 + 1) (by omega) h1
        · rw [ite_eq_right h1]
          have := cycleHead_le_of_isCycleDecomp hcan.1 (by omega : p₂.1 + 1 < cs.length)
          omega
      exact (hdes_iff.mp hp_gt) hs_gt
  · left
    have hxL : x ∈ L := by
      rw [← habs₁]; exact (mem_cycleLastAbsSet_iff_isLastPos hcan.1 hp₁).mpr hlast₁
    have hx1L : x + 1 ∉ L := by
      rw [← habs₂, mem_cycleLastAbsSet_iff_isLastPos hcan.1 hp₂]
      exact fun h ↦ not_isLastPos_and_isNonLastPos ⟨h, hnl₂⟩
    have heq₂ : evalSigned σ (x + 1) = evalSigned π (x + 1) := (hf₂.1 hnl₂).symm
    have hsig₁ : evalSigned σ x = cycleHead cs p₁.1 := by
      rw [evalSigned_cycleDecompToSignedPerm hcan.1 hx1 (by omega), ← habs₁,
        cycleNextVal_entryAt hcan.1 hp₁, nextAtPos_of_isLastPos hlast₁]
    have hsig₂ : evalSigned σ (x + 1) = entryAt cs (p₂.1, p₂.2 + 1) := by
      rw [evalSigned_cycleDecompToSignedPerm hcan.1 (by omega) (by omega), ← habs₂,
        cycleNextVal_entryAt hcan.1 hp₂, nextAtPos_of_isNonLastPos hnl₂]
    have hj₁_lt : p₁.1 < cs.length := ((mem_allPositions_iff cs p₁).mp hp₁).1
    have hj₂_lt : p₂.1 < cs.length := ((mem_allPositions_iff cs p₂).mp hp₂).1
    have hpi₁_gt : evalSigned σ x < evalSigned π x := by
      rw [hsig₁, hf₁.2 hlast₁]
      by_cases h1 : p₁.1 + 1 < cs.length
      · rw [ite_eq_left h1]; exact hinc p₁.1 (p₁.1 + 1) (by omega) h1
      · rw [ite_eq_right h1]; have := cycleHead_le_of_isCycleDecomp hcan.1 hj₁_lt; omega
    have hp₁_lt_p₂ : p₁.1 < p₂.1 := by
      by_contra hnot_lt
      have hp₂_le : p₂.1 ≤ p₁.1 := by omega
      have hlt_s : evalSigned σ (x + 1) < evalSigned σ x := by
        rw [hsig₂, hsig₁]
        have hstrict := hwithin p₂.1 hj₂_lt (p₂.2 + 1) (by omega) hnl₂.2
        rcases eq_or_lt_of_le hp₂_le with hjeq | hjlt
        · rw [← hjeq]; exact hstrict
        · exact lt_of_lt_of_le hstrict (le_of_lt (hinc p₂.1 p₁.1 hjlt hj₁_lt))
      have hlt_p : evalSigned π (x + 1) < evalSigned π x := by omega
      exact (hdes_iff.mp hlt_p) hlt_s
    have hsig_lt : evalSigned σ x < evalSigned σ (x + 1) := by
      by_contra hge
      have hgt : evalSigned σ (x + 1) < evalSigned σ x := by omega
      have hp_gt : evalSigned π (x + 1) < evalSigned π x := by omega
      exact (hdes_iff.mp hp_gt) hgt
    have hpi_gt : evalSigned π (x + 1) < evalSigned π x := hdes_iff.mpr (by omega)
    exact ⟨hxL, hx1L, ⟨p₁, p₂, hlast₁, hnl₂, habs₁, habs₂, hp₁_lt_p₂⟩, hsig_lt, heq₂, hpi_gt⟩
  · right
    have hxL : x ∉ L := by
      rw [← habs₁, mem_cycleLastAbsSet_iff_isLastPos hcan.1 hp₁]
      exact fun h ↦ not_isLastPos_and_isNonLastPos ⟨h, hnl₁⟩
    have hx1L : x + 1 ∈ L := by
      rw [← habs₂]; exact (mem_cycleLastAbsSet_iff_isLastPos hcan.1 hp₂).mpr hlast₂
    have heq₁ : evalSigned σ x = evalSigned π x := (hf₁.1 hnl₁).symm
    have hsig₂ : evalSigned σ (x + 1) = cycleHead cs p₂.1 := by
      rw [evalSigned_cycleDecompToSignedPerm hcan.1 (by omega) (by omega), ← habs₂,
        cycleNextVal_entryAt hcan.1 hp₂, nextAtPos_of_isLastPos hlast₂]
    have hsig₁ : evalSigned σ x = entryAt cs (p₁.1, p₁.2 + 1) := by
      rw [evalSigned_cycleDecompToSignedPerm hcan.1 hx1 (by omega), ← habs₁,
        cycleNextVal_entryAt hcan.1 hp₁, nextAtPos_of_isNonLastPos hnl₁]
    have hj₁_lt : p₁.1 < cs.length := ((mem_allPositions_iff cs p₁).mp hp₁).1
    have hj₂_lt : p₂.1 < cs.length := ((mem_allPositions_iff cs p₂).mp hp₂).1
    have hpi₂_gt : evalSigned σ (x + 1) < evalSigned π (x + 1) := by
      rw [hsig₂, hf₂.2 hlast₂]
      by_cases h2 : p₂.1 + 1 < cs.length
      · rw [ite_eq_left h2]; exact hinc p₂.1 (p₂.1 + 1) (by omega) h2
      · rw [ite_eq_right h2]; have := cycleHead_le_of_isCycleDecomp hcan.1 hj₂_lt; omega
    have hp₂_lt_p₁ : p₂.1 < p₁.1 := by
      by_contra hnot_lt
      have hp₁_le : p₁.1 ≤ p₂.1 := by omega
      have hlt_s : evalSigned σ x < evalSigned σ (x + 1) := by
        rw [hsig₁, hsig₂]
        have hstrict := hwithin p₁.1 hj₁_lt (p₁.2 + 1) (by omega) hnl₁.2
        rcases eq_or_lt_of_le hp₁_le with hjeq | hjlt
        · rw [← hjeq]; exact hstrict
        · exact lt_of_lt_of_le hstrict (le_of_lt (hinc p₁.1 p₂.1 hjlt hj₂_lt))
      have hlt_p : evalSigned π (x + 1) < evalSigned π x := hdes_iff.mpr (by omega)
      omega
    have hsig_gt : evalSigned σ (x + 1) < evalSigned σ x := by
      by_contra hge
      have hlt_p : evalSigned π (x + 1) < evalSigned π x := hdes_iff.mpr hge
      omega
    have hpi_lt : evalSigned π x < evalSigned π (x + 1) := by
      have hnot_p : ¬ evalSigned π (x + 1) < evalSigned π x := fun hp ↦ (hdes_iff.mp hp) hsig_gt
      omega
    exact ⟨hxL, hx1L, ⟨p₂, p₁, hlast₂, hnl₁, habs₂, habs₁, hp₂_lt_p₁⟩, hsig_gt, heq₁, hpi_lt⟩
  · exfalso
    rw [hf₁.1 hnl₁, hf₂.1 hnl₂] at hdes_iff
    tauto

/-- Lemma 3.6 (`\label{lem:algstart}`, `main.tex:409-424`): initial properties (a)–(c) of the cycle
decomposition $\sigma = \sigma_1 \dots \sigma_m$ formed at line `\ref{line:starting}` of
Algorithm 1. -/
theorem alg1InitCycles_properties {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) :
    let cs := alg1InitCycles n π
    let σ := cycleDecompToSignedPerm n cs
    let L := cycleLastAbsSet cs
    ((∀ i₁ i₂, i₁ < i₂ → i₂ < cs.length → cycleHead cs i₁ < cycleHead cs i₂) ∧
      (∀ j < cs.length, ∀ i ≤ j, ∀ r < (cs.getD i []).length,
        entryAt cs (i, r) ≤ cycleHead cs j)) ∧
    ((∀ x, 1 ≤ x → x ≤ n → x ∉ L → evalSigned π x = evalSigned σ x) ∧
      (∀ x, 1 ≤ x → x ≤ n → x ∈ L → evalSigned σ x < evalSigned π x)) ∧
    (∀ x, 1 ≤ x → x ≤ n - 1 → x ∈ desSymmDiff π σ →
      (x ∈ L ∧ x + 1 ∉ L ∧
        (∃ p₁ p₂ : ℕ × ℕ, IsLastPos cs p₁ ∧ IsNonLastPos cs p₂ ∧
          (entryAt cs p₁).natAbs = x ∧ (entryAt cs p₂).natAbs = x + 1 ∧ p₁.1 < p₂.1) ∧
        evalSigned σ x < evalSigned σ (x + 1) ∧
        evalSigned σ (x + 1) = evalSigned π (x + 1) ∧
        evalSigned π (x + 1) < evalSigned π x) ∨
      (x ∉ L ∧ x + 1 ∈ L ∧
        (∃ p₁ p₂ : ℕ × ℕ, IsLastPos cs p₁ ∧ IsNonLastPos cs p₂ ∧
          (entryAt cs p₁).natAbs = x + 1 ∧ (entryAt cs p₂).natAbs = x ∧ p₁.1 < p₂.1) ∧
        evalSigned σ (x + 1) < evalSigned σ x ∧
        evalSigned σ x = evalSigned π x ∧
        evalSigned π x < evalSigned π (x + 1))) := by
  set cs := alg1InitCycles n π
  set σ := cycleDecompToSignedPerm n cs
  set L := cycleLastAbsSet cs
  obtain ⟨hcan, hconcat⟩ := isCanonicalCycleDecomp_alg1InitCycles hπ
  have hpi_eq : cycleDecompToSignedPerm (n + 1) [concatWithMax n cs] = π := by
    rw [hconcat, cycleDecompToSignedPerm_singleCycleWithLastMax hπ]
  obtain ⟨hinc, _, hmax_le⟩ := canonical_heads_and_bounds hcan
  refine ⟨⟨hinc, hmax_le⟩, ⟨?_, ?_⟩, ?_⟩
  · intro x hx1 hxn hxL
    obtain ⟨p, hp, habs⟩ := exists_mem_allPositions_of_mem_Icc hcan.1 hx1 hxn
    have hnl : IsNonLastPos cs p := by
      rcases isLastPos_or_isNonLastPos hp with hlast | hnl
      · exfalso; exact hxL (habs ▸ (mem_cycleLastAbsSet_iff_isLastPos hcan.1 hp).mpr hlast)
      · exact hnl
    have hf := (evalSigned_concatWithMax_at_pos hcan.1 hp).1 hnl
    rwa [hpi_eq, habs] at hf
  · intro x hx1 hxn hxL
    obtain ⟨p, hp, habs⟩ := exists_mem_allPositions_of_mem_Icc hcan.1 hx1 hxn
    have hlast : IsLastPos cs p :=
      (mem_cycleLastAbsSet_iff_isLastPos hcan.1 hp).mp (habs.symm ▸ hxL)
    have hf := (evalSigned_concatWithMax_at_pos hcan.1 hp).2 hlast
    rw [hpi_eq, habs] at hf
    have hsig : evalSigned σ x = cycleHead cs p.1 := by
      rw [evalSigned_cycleDecompToSignedPerm hcan.1 hx1 hxn, ← habs,
        cycleNextVal_entryAt hcan.1 hp, nextAtPos_of_isLastPos hlast]
    rw [hsig, hf]
    have hj_lt : p.1 < cs.length := ((mem_allPositions_iff cs p).mp hp).1
    by_cases h1 : p.1 + 1 < cs.length
    · rw [ite_eq_left h1]; exact hinc p.1 (p.1 + 1) (by omega) h1
    · rw [ite_eq_right h1]
      have hle : cycleHead cs p.1 ≤ n := cycleHead_le_of_isCycleDecomp hcan.1 hj_lt
      omega
  · intro x hx1 hxn hmem
    rw [← hpi_eq] at hmem
    have hcases := desSymmDiff_concatWithMax_cases hcan hx1 hxn hmem
    dsimp only at hcases
    rwa [hpi_eq] at hcases

/-- Lemma 3.7 (`\label{cor:algstart}`, `main.tex:437-439`): at the start of Algorithm 1, if $x$ is
the last entry of some cycle of $\sigma$, $\epsilon \in \{-1, 1\}$, $P_{\pi, \sigma}(|x|,
|x + \epsilon|) = \texttt{True}$, and $P_{\pi, \sigma}(|x|, |x - \epsilon|) = \texttt{False}$ with
$|x - \epsilon| \in [n]$, then $\sigma(|x|) < \sigma(|x - \epsilon|) < \sigma(|x + \epsilon|)$
cannot occur. -/
theorem not_sigma_between_of_alg1InitCycles {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) {px : ℕ × ℕ}
    (hpx : IsLastPos (alg1InitCycles n π) px) {ε : ℤ} (hε : ε = -1 ∨ ε = 1)
    (hpt : swapPred n π (cycleDecompToSignedPerm n (alg1InitCycles n π))
      (entryAt (alg1InitCycles n π) px).natAbs
      (entryAt (alg1InitCycles n π) px + ε).natAbs = true)
    (hpf : swapPred n π (cycleDecompToSignedPerm n (alg1InitCycles n π))
      (entryAt (alg1InitCycles n π) px).natAbs
      (entryAt (alg1InitCycles n π) px - ε).natAbs = false)
    (hxm : 1 ≤ (entryAt (alg1InitCycles n π) px - ε).natAbs ∧
      (entryAt (alg1InitCycles n π) px - ε).natAbs ≤ n) :
    let cs := alg1InitCycles n π
    let σ := cycleDecompToSignedPerm n cs
    let x := entryAt cs px
    ¬ (evalSigned σ x.natAbs < evalSigned σ (x - ε).natAbs ∧
      evalSigned σ (x - ε).natAbs < evalSigned σ (x + ε).natAbs) := by
  dsimp only
  rintro ⟨hlt1, hlt2⟩
  obtain ⟨hcan, hconcat⟩ := isCanonicalCycleDecomp_alg1InitCycles hπ
  have hpi_eq : cycleDecompToSignedPerm (n + 1) [concatWithMax n (alg1InitCycles n π)] = π := by
    rw [hconcat, cycleDecompToSignedPerm_singleCycleWithLastMax hπ]
  have hprops := alg1InitCycles_properties hπ
  dsimp only at hprops
  obtain ⟨⟨hinc, _⟩, ⟨hb_notL, _⟩, hc⟩ := hprops
  have hx_mem : entryAt (alg1InitCycles n π) px ∈ (alg1InitCycles n π).flatten := by
    rw [← map_entryAt_allPositions]; exact List.mem_map_of_mem hpx.1
  have hax_bds : 1 ≤ (entryAt (alg1InitCycles n π) px).natAbs ∧
      (entryAt (alg1InitCycles n π) px).natAbs ≤ n := hcan.1.2.2.2 _ hx_mem
  have hax_L : (entryAt (alg1InitCycles n π) px).natAbs ∈ cycleLastAbsSet (alg1InitCycles n π) :=
    (mem_cycleLastAbsSet_iff_isLastPos hcan.1 hpx.1).mpr hpx
  have hsig_ax : evalSigned (cycleDecompToSignedPerm n (alg1InitCycles n π))
      (entryAt (alg1InitCycles n π) px).natAbs = cycleHead (alg1InitCycles n π) px.1 := by
    rw [evalSigned_cycleDecompToSignedPerm hcan.1 hax_bds.1 hax_bds.2,
      cycleNextVal_entryAt hcan.1 hpx.1, nextAtPos_of_isLastPos hpx]
  have hf_ax := (evalSigned_concatWithMax_at_pos hcan.1 hpx.1).2 hpx
  rw [hpi_eq] at hf_ax
  generalize hx_eq : entryAt (alg1InitCycles n π) px = x at *
  generalize hcs_eq : alg1InitCycles n π = cs at *
  generalize hsig_eq : cycleDecompToSignedPerm n cs = σ at *
  obtain ⟨hdiff_p, hbds_p, hdes_p⟩ :=
    (swapPred_eq_true_iff n π σ x.natAbs (x + ε).natAbs).mp hpt
  have heq_p :
      px.1 + 1 < cs.length ∧
      evalSigned π x.natAbs = cycleHead cs (px.1 + 1) ∧
      evalSigned σ x.natAbs < evalSigned σ (x + ε).natAbs ∧
      evalSigned σ (x + ε).natAbs = evalSigned π (x + ε).natAbs ∧
      evalSigned π (x + ε).natAbs < evalSigned π x.natAbs := by
    have hd_cases := hc (min x.natAbs (x + ε).natAbs) hbds_p.1 hbds_p.2 hdes_p
    rcases hdiff_p with h_ax_ap | h_ap_ax
    · have hmin : min x.natAbs (x + ε).natAbs = x.natAbs :=
        Nat.min_eq_left (Nat.le_of_succ_le (le_of_eq h_ax_ap))
      rw [hmin, h_ax_ap] at hd_cases
      rcases hd_cases with
        ⟨_, _, ⟨p₁, p₂, hl₁, hnl₂, hp1_abs, _, hp12⟩, hs1, hs2, hp_lt⟩ | ⟨hnot, _⟩
      · have hpx_eq : px = p₁ :=
          inj_pos_of_natAbs_eq hcan.1 hpx.1 hl₁.1 ((congrArg Int.natAbs hx_eq).trans hp1_abs.symm)
        subst hpx_eq
        have hj1 : px.1 + 1 < cs.length := by
          have := ((mem_allPositions_iff cs p₂).mp hnl₂.1).1
          omega
        rw [ite_eq_left hj1] at hf_ax
        exact ⟨hj1, hf_ax, hs1, hs2, hp_lt⟩
      · exact absurd hax_L hnot
    · have hmin : min x.natAbs (x + ε).natAbs = (x + ε).natAbs :=
        Nat.min_eq_right (Nat.le_of_succ_le (le_of_eq h_ap_ax))
      rw [hmin, h_ap_ax] at hd_cases
      rcases hd_cases with
        ⟨_, hnot, _⟩ | ⟨_, _, ⟨p₁, p₂, hl₁, hnl₂, hp1_abs, _, hp12⟩, hs1, hs2, hp_lt⟩
      · exact absurd hax_L hnot
      · have hpx_eq : px = p₁ :=
          inj_pos_of_natAbs_eq hcan.1 hpx.1 hl₁.1 ((congrArg Int.natAbs hx_eq).trans hp1_abs.symm)
        subst hpx_eq
        have hj1 : px.1 + 1 < cs.length := by
          have := ((mem_allPositions_iff cs p₂).mp hnl₂.1).1
          omega
        rw [ite_eq_left hj1] at hf_ax
        exact ⟨hj1, hf_ax, hs1, hs2, hp_lt⟩
  clear hx_eq
  have hdiff_m : x.natAbs + 1 = (x - ε).natAbs ∨ (x - ε).natAbs + 1 = x.natAbs := by
    rcases hε with rfl | rfl <;> omega
  have hbds_m : 1 ≤ min x.natAbs (x - ε).natAbs ∧ min x.natAbs (x - ε).natAbs ≤ n - 1 := by omega
  have hnot_des_m : min x.natAbs (x - ε).natAbs ∉ desSymmDiff π σ := by
    intro hmem
    have ht : swapPred n π σ x.natAbs (x - ε).natAbs = true :=
      (swapPred_eq_true_iff n π σ x.natAbs (x - ε).natAbs).mpr ⟨hdiff_m, hbds_m, hmem⟩
    rw [hpf] at ht
    exact Bool.false_ne_true ht
  have hpi_am_gt : evalSigned π x.natAbs < evalSigned π (x - ε).natAbs := by
    rw [mem_desSymmDiff_iff, mem_descentSet_iff, mem_descentSet_iff] at hnot_des_m
    have hpi_ne : evalSigned π x.natAbs ≠ evalSigned π (x - ε).natAbs :=
      evalSigned_ne_of_ne π hax_bds.1 (by omega) hxm.1 (by omega) (by omega)
    rcases hdiff_m with h1 | h2
    · have hm0 : min x.natAbs (x - ε).natAbs = x.natAbs := by omega
      rw [hm0, h1] at hnot_des_m
      omega
    · have hm0 : min x.natAbs (x - ε).natAbs = (x - ε).natAbs := by omega
      rw [hm0, h2] at hnot_des_m
      omega
  by_cases ham_L : (x - ε).natAbs ∈ cycleLastAbsSet cs
  · obtain ⟨pm, hpm, hpm_abs⟩ := exists_mem_allPositions_of_mem_Icc hcan.1 hxm.1 hxm.2
    have hlast_m : IsLastPos cs pm :=
      (mem_cycleLastAbsSet_iff_isLastPos hcan.1 hpm).mp (hpm_abs.symm ▸ ham_L)
    have hf_m := (evalSigned_concatWithMax_at_pos hcan.1 hpm).2 hlast_m
    rw [hpi_eq, hpm_abs] at hf_m
    have hsig_am : evalSigned σ (x - ε).natAbs = cycleHead cs pm.1 := by
      rw [← hsig_eq, evalSigned_cycleDecompToSignedPerm hcan.1 hxm.1 hxm.2, ← hpm_abs,
        cycleNextVal_entryAt hcan.1 hpm, nextAtPos_of_isLastPos hlast_m]
    have hpx_lt_pm : px.1 < pm.1 := by
      by_contra hle
      have hpm_le : pm.1 ≤ px.1 := by omega
      have hpm1_le : pm.1 + 1 ≤ px.1 + 1 := by omega
      have hpm1_lt : pm.1 + 1 < cs.length := by have := heq_p.1; omega
      rw [hf_m, ite_eq_left hpm1_lt, heq_p.2.1] at hpi_am_gt
      rcases eq_or_lt_of_le hpm1_le with heq_idx | hlt_idx
      · rw [heq_idx] at hpi_am_gt; exact lt_irrefl _ hpi_am_gt
      · exact lt_asymm hpi_am_gt (hinc _ _ hlt_idx heq_p.1)
    have hge_head : cycleHead cs (px.1 + 1) ≤ evalSigned σ (x - ε).natAbs := by
      rw [hsig_am]
      have hpm_lt : pm.1 < cs.length := ((mem_allPositions_iff cs pm).mp hpm).1
      rcases eq_or_lt_of_le (show px.1 + 1 ≤ pm.1 by omega) with heq_idx | hlt_idx
      · rw [heq_idx]
      · exact le_of_lt (hinc _ _ hlt_idx hpm_lt)
    have h1 := heq_p.2.1
    have h2 := heq_p.2.2.2.1
    have h3 := heq_p.2.2.2.2
    omega
  · have heq_am : evalSigned π (x - ε).natAbs = evalSigned σ (x - ε).natAbs :=
      hb_notL (x - ε).natAbs hxm.1 hxm.2 ham_L
    have h2 := heq_p.2.2.2.1
    have h3 := heq_p.2.2.2.2
    omega

/-- Lemma 3.9 (`\label{lem:basecase}`, `main.tex:485-487`): the order properties (A)–(D) hold at
the start of Algorithm 1 (`j = 0`, `cs = alg1InitCycles n π`, `swapped = ∅`). -/
theorem orderProperties_alg1InitCycles {n : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) :
    OrderProperties n π (alg1InitCycles n π) 0 (alg1InitCycles n π) ∅ := by
  set cs := alg1InitCycles n π
  obtain ⟨hcan, hconcat⟩ := isCanonicalCycleDecomp_alg1InitCycles hπ
  have hpi_eq : cycleDecompToSignedPerm (n + 1) [concatWithMax n cs] = π := by
    rw [hconcat, cycleDecompToSignedPerm_singleCycleWithLastMax hπ]
  obtain ⟨hinc, hwithin, hmax_le⟩ := canonical_heads_and_bounds hcan
  have hprops := alg1InitCycles_properties hπ
  dsimp only at hprops
  obtain ⟨_, _, hc⟩ := hprops
  refine ⟨hcan.1, rfl, fun _ _ ↦ rfl, ⟨fun _ _ _ _ _ _ ↦ Iff.rfl, hwithin⟩, ⟨hinc, hmax_le⟩,
    ?_, ?_⟩
  · intro a ha1 han k hk1 hk
    set σ := cycleDecompToSignedPerm n cs
    obtain ⟨p, hp, habs⟩ := exists_mem_allPositions_of_mem_Icc hcan.1 ha1 han
    have hf := evalSigned_concatWithMax_at_pos hcan.1 hp
    rw [hpi_eq, habs] at hf
    change (IsNonLastPos cs p → evalSigned π a = evalSigned σ a) ∧
      (IsLastPos cs p → evalSigned π a =
        if p.1 + 1 < cs.length then cycleHead cs (p.1 + 1) else (n + 1 : ℤ)) at hf
    have hp_lt : p.1 < cs.length := ((mem_allPositions_iff cs p).mp hp).1
    rcases isLastPos_or_isNonLastPos hp with hlast | hnl
    · have hsig : evalSigned σ a = cycleHead cs p.1 := by
        rw [evalSigned_cycleDecompToSignedPerm hcan.1 ha1 han, ← habs,
          cycleNextVal_entryAt hcan.1 hp, nextAtPos_of_isLastPos hlast]
      have hpi := hf.2 hlast
      refine ⟨⟨fun hgt ↦ ?_, fun hge ↦ ?_⟩, fun _ ↦ ⟨⟨fun heq ↦ ?_, fun heq ↦ ?_⟩, by simp⟩⟩
      · rw [hsig]
        have hk_le : k ≤ p.1 := by
          by_contra hlt_kp
          have hp1_le : p.1 + 1 ≤ k := by omega
          have hp1_lt : p.1 + 1 < cs.length := by omega
          rw [hpi, ite_eq_left hp1_lt] at hgt
          rcases eq_or_lt_of_le hp1_le with heq_k | hlt_k
          · rw [heq_k] at hgt; exact lt_irrefl _ hgt
          · exact lt_asymm hgt (hinc _ _ hlt_k hk)
        rcases eq_or_lt_of_le hk_le with rfl | hlt_kp
        · exact le_rfl
        · exact le_of_lt (hinc k p.1 hlt_kp hp_lt)
      · rw [hsig] at hge
        have hk_le : k ≤ p.1 := by
          by_contra hlt_kp
          exact not_lt_of_ge hge (hinc p.1 k (by omega) hk)
        rw [hpi]
        by_cases hp1 : p.1 + 1 < cs.length
        · rw [ite_eq_left hp1]
          exact hinc k (p.1 + 1) (by omega) hp1
        · rw [ite_eq_right hp1]
          have hle_k : cycleHead cs k ≤ n := cycleHead_le_of_isCycleDecomp hcan.1 hk
          omega
      · rw [hsig] at heq
        have hk_eq : p.1 = k := by
          rcases lt_trichotomy p.1 k with hlt | rfl | hgt
          · exact absurd heq (ne_of_lt (hinc p.1 k hlt hk))
          · rfl
          · exact absurd heq.symm (ne_of_lt (hinc k p.1 hgt hp_lt))
        rw [← hk_eq, ← entryAt_of_isLastPos hlast, habs]
      · have hlast_k := isLastPos_last_of_lt hcan.1 hk
        have hent_k : (entryAt cs (k, (cs.getD k []).length - 1)).natAbs = a := by
          rw [entryAt_of_isLastPos hlast_k, heq]
        have hpeq := inj_pos_of_natAbs_eq hcan.1 hp hlast_k.1 (habs.trans hent_k.symm)
        rw [hsig, hpeq]
    · have hpi := hf.1 hnl
      have hsig : evalSigned σ a = entryAt cs (p.1, p.2 + 1) := by
        rw [evalSigned_cycleDecompToSignedPerm hcan.1 ha1 han, ← habs,
          cycleNextVal_entryAt hcan.1 hp, nextAtPos_of_isNonLastPos hnl]
      have hstrict_ne : evalSigned σ a ≠ cycleHead cs k := by
        rw [hsig]
        intro heq
        have hp_next : (p.1, p.2 + 1) ∈ allPositions cs :=
          (mem_allPositions_iff cs (p.1, p.2 + 1)).mpr ⟨hp_lt, hnl.2⟩
        have hpos_k : 0 < (cs.getD k []).length :=
          List.length_pos_iff.mpr (getD_ne_nil_of_isCycleDecomp hcan.1 hk)
        have hp_head : (k, 0) ∈ allPositions cs :=
          (mem_allPositions_iff cs (k, 0)).mpr ⟨hk, hpos_k⟩
        have hpeq := inj_pos_of_natAbs_eq hcan.1 hp_next hp_head (congrArg Int.natAbs heq)
        have := (Prod.mk.inj hpeq).2
        omega
      refine ⟨⟨fun hgt ↦ ?_, fun hge ↦ ?_⟩, fun _ ↦ ⟨⟨fun heq ↦ absurd heq hstrict_ne,
        fun heq ↦ ?_⟩, by simp⟩⟩
      · rw [hpi] at hgt; omega
      · rw [hpi]; omega
      · exfalso
        have hlast_k := isLastPos_last_of_lt hcan.1 hk
        have hent_k : (entryAt cs (k, (cs.getD k []).length - 1)).natAbs = a := by
          rw [entryAt_of_isLastPos hlast_k, heq]
        have hpeq := inj_pos_of_natAbs_eq hcan.1 hp hlast_k.1 (habs.trans hent_k.symm)
        exact not_isLastPos_and_isNonLastPos ⟨hpeq ▸ hlast_k, hnl⟩
  · intro d hd1 hdn hmem
    rcases hc d hd1 hdn hmem with
      ⟨_, _, ⟨p₁, p₂, hl₁, hnl₂, ha₁, ha₂, hp12⟩, hs1, _, hp1⟩ |
      ⟨_, _, ⟨p₁, p₂, hl₁, hnl₂, ha₁, ha₂, hp12⟩, hs1, _, hp1⟩
    · exact Or.inl ⟨p₁, p₂, Nat.zero_le _, hl₁, ha₁, hp12, hnl₂, ha₂, hp1, hs1⟩
    · exact Or.inr ⟨p₁, p₂, Nat.zero_le _, hl₁, ha₁, hp12, hnl₂, ha₂, hp1, hs1⟩

/-- Lemma 3.10 (`\label{lem:no_swaps}`, `main.tex:498-500`): if `OrderProperties` holds at
iteration `j` and no swaps occur in iteration `j` (both `swapPred` checks at `z = cycleLast cs j`
are `false`), then `OrderProperties` holds at iteration `j + 1`. -/
theorem orderProperties_succ_of_no_swaps {n : ℕ} {π : SignedPerm (n + 1)}
    {initCs cs : List (List ℤ)} {j : ℕ} {swapped : Finset ℕ}
    (hop : OrderProperties n π initCs j cs swapped) (hj : j < cs.length)
    (hpm : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j - 1).natAbs = false)
    (hpp : swapPred n π (cycleDecompToSignedPerm n cs)
      (cycleLast cs j).natAbs (cycleLast cs j + 1).natAbs = false) :
    OrderProperties n π initCs (j + 1) cs swapped := by
  refine ⟨hop.isCycleDecomp, hop.length_eq, hop.cycle_length_eq, hop.op_relative, hop.op_first,
    fun a ha1 han k hk1 hk ↦ hop.op_large a ha1 han k (by omega) hk, ?_⟩
  intro d hd1 hdn hmem
  set σ := cycleDecompToSignedPerm n cs
  have hlast_j := isLastPos_last_of_lt hop.isCycleDecomp hj
  set z := cycleLast cs j
  have hz_bds : 1 ≤ z.natAbs ∧ z.natAbs ≤ n := by
    have hz_eq : z = entryAt cs (j, (cs.getD j []).length - 1) :=
      (entryAt_of_isLastPos hlast_j).symm
    rw [hz_eq]
    refine hop.isCycleDecomp.2.2.2 _ ?_
    rw [← map_entryAt_allPositions]; exact List.mem_map_of_mem hlast_j.1
  rcases hop.op_descents d hd1 hdn hmem with
    ⟨p₁, p₂, hjp₁, hl₁, ha₁, hp12, hnl₂, ha₂, hpi, hsig⟩ |
    ⟨p₁, p₂, hjp₁, hl₁, ha₁, hp12, hnl₂, ha₂, hpi, hsig⟩
  · have hp₁_ne : p₁.1 ≠ j := by
      intro hjeq
      have hl1_2 := hl₁.2
      have hlj_2 := hlast_j.2
      dsimp only at hlj_2
      rw [hjeq] at hl1_2
      have hpeq : p₁ = (j, (cs.getD j []).length - 1) := Prod.ext hjeq (by omega)
      have hzd : z.natAbs = d := by
        rw [← ha₁, hpeq, entryAt_of_isLastPos hlast_j]
      rcases le_or_gt 0 z with hz_pos | hz_neg
      · have hz1 : (z + 1).natAbs = d + 1 := by omega
        have ht : swapPred n π σ z.natAbs (z + 1).natAbs = true := by
          rw [hzd, hz1, swapPred_eq_true_iff]
          exact ⟨Or.inl rfl, ⟨by omega, by omega⟩, by simpa using hmem⟩
        rw [hpp] at ht; exact Bool.false_ne_true ht
      · have hz1 : (z - 1).natAbs = d + 1 := by omega
        have ht : swapPred n π σ z.natAbs (z - 1).natAbs = true := by
          rw [hzd, hz1, swapPred_eq_true_iff]
          exact ⟨Or.inl rfl, ⟨by omega, by omega⟩, by simpa using hmem⟩
        rw [hpm] at ht; exact Bool.false_ne_true ht
    exact Or.inl ⟨p₁, p₂, by omega, hl₁, ha₁, hp12, hnl₂, ha₂, hpi, hsig⟩
  · have hp₁_ne : p₁.1 ≠ j := by
      intro hjeq
      have hl1_2 := hl₁.2
      have hlj_2 := hlast_j.2
      dsimp only at hlj_2
      rw [hjeq] at hl1_2
      have hpeq : p₁ = (j, (cs.getD j []).length - 1) := Prod.ext hjeq (by omega)
      have hzd : z.natAbs = d + 1 := by
        rw [← ha₁, hpeq, entryAt_of_isLastPos hlast_j]
      rcases le_or_gt 0 z with hz_pos | hz_neg
      · have hz1 : (z - 1).natAbs = d := by omega
        have ht : swapPred n π σ z.natAbs (z - 1).natAbs = true := by
          rw [hzd, hz1, swapPred_eq_true_iff]
          exact ⟨Or.inr rfl, ⟨by omega, by omega⟩, by simpa using hmem⟩
        rw [hpm] at ht; exact Bool.false_ne_true ht
      · have hz1 : (z + 1).natAbs = d := by omega
        have ht : swapPred n π σ z.natAbs (z + 1).natAbs = true := by
          rw [hzd, hz1, swapPred_eq_true_iff]
          exact ⟨Or.inr rfl, ⟨by omega, by omega⟩, by simpa using hmem⟩
        rw [hpp] at ht; exact Bool.false_ne_true ht
    exact Or.inr ⟨p₁, p₂, by omega, hl₁, ha₁, hp12, hnl₂, ha₂, hpi, hsig⟩

end Papers.arxiv_2508_02432
