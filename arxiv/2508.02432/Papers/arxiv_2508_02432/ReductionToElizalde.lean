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

public import «Papers».arxiv_2508_02432.InverseBijection

/-!
# Reduction to Elizalde's Bijection (Appendix A and Theorem 1.1)

Formalization of Appendix A (`\label{appendix:A}`, `main.tex:1153-1204`) and Theorem 1.1
(`\label{thm:elizalde}`, `main.tex:79-83`) of Kevin Liu, *Descent sets of cyclic permutations in
types B and D* (`arXiv:2508.02432`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2508.02432».IsAllPosCycleDecomp`: strict positivity predicate for cycle
  decompositions.
- `Papers.«arxiv-2508.02432».obs_reduction1`, `Papers.«arxiv-2508.02432».obs_reduction2`,
  `Papers.«arxiv-2508.02432».obs_reduction3`: Observations 1–3 reducing Algorithm 1 on
  unsigned cyclic permutations $\mathfrak{C}_{S, n + 1}$ to its unsigned form.
- `Papers.«arxiv-2508.02432».elizaldeSwapEntries`, `Papers.«arxiv-2508.02432».elizaldeCycleToPerm`,
  `Papers.«arxiv-2508.02432».elizaldeInitCycles`, `Papers.«arxiv-2508.02432».elizaldeWhile2`,
  `Papers.«arxiv-2508.02432».elizaldeWhile1`, `Papers.«arxiv-2508.02432».elizaldeForStep`,
  `Papers.«arxiv-2508.02432».elizaldeCycles`, `Papers.«arxiv-2508.02432».elizaldePhi`:
  unsigned Algorithm 3 (`\label{algorithm3}`) directly on `Equiv.Perm (Fin (n + 1))`.
- `Papers.«arxiv-2508.02432».permEmbedHom_elizaldePhi_eq_Phi`,
  `Papers.«arxiv-2508.02432».elizaldePhi_eq_phi_perm`: agreement between Algorithm 3 and the
  restriction of $\Phi$ and $\phi$ to $\mathfrak{C}_{S, n + 1}$.
- `Papers.«arxiv-2508.02432».elizaldePsi`, `Papers.«arxiv-2508.02432».elizaldeEquiv`,
  `Papers.«arxiv-2508.02432».thm_elizalde`, `Papers.«arxiv-2508.02432».thm_elizalde_exists`:
  Elizalde's descent-preserving bijection $\mathfrak{C}_{S, n + 1} \simeq S_n$
  (`\label{thm:elizalde}`).
-/

public section

namespace Papers.arxiv_2508_02432

section PrivateHelpers

private lemma ite_t {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma ite_f {α : Sort*} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := ite_eq_right_iff.mpr fun hp ↦ absurd hp h

private lemma cycle_len_pos {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) {k : ℕ}
    (hk : k < cs.length) : 0 < (cs.getD k []).length := by
  simp [List.length_pos_iff, List.getD_eq_getElem?_getD, hk, hcd.1 _ (List.getElem_mem hk)]

private lemma cycle_len_le {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs) (j : ℕ) :
    (cs.getD j []).length ≤ n := by
  by_cases hj : j < cs.length
  · rw [show cs.getD j [] = cs[j] by simp [List.getD_eq_getElem?_getD, hj], ← hcd.2.2.1]
    exact List.Sublist.length_le (List.sublist_flatten_of_mem (List.getElem_mem hj))
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]

private lemma mk_mem_allPositions {cs : List (List ℤ)} {i r : ℕ} (hi : i < cs.length)
    (hr : r < (cs.getD i []).length) : (i, r) ∈ allPositions cs :=
  (mem_allPositions_iff cs (i, r)).mpr ⟨hi, hr⟩

private lemma entryAt_natAbs_bds {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) :
    1 ≤ (entryAt cs p).natAbs ∧ (entryAt cs p).natAbs ≤ n :=
  hcd.2.2.2 _ (by rw [← map_entryAt_allPositions]; exact List.mem_map_of_mem hp)

private lemma inj_pos_of_natAbs_eq' {n : ℕ} {cs : List (List ℤ)} (hcd : IsCycleDecomp n cs)
    {p₁ p₂ : ℕ × ℕ} (hp₁ : p₁ ∈ allPositions cs) (hp₂ : p₂ ∈ allPositions cs)
    (heq : (entryAt cs p₁).natAbs = (entryAt cs p₂).natAbs) : p₁ = p₂ :=
  ((List.nodup_map_iff_inj_on (nodup_allPositions cs)).mp
    (by simpa [← map_entryAt_allPositions, List.map_map] using hcd.2.1)) p₁ hp₁ p₂ hp₂ heq

private lemma negStat_permEmbedHom_eq_zero {m : ℕ} (ω : Equiv.Perm (Fin m)) :
    negStat (SignedPerm.permEmbedHom m ω) = 0 := by
  rw [negStat_eq_negCount, SignedPerm.negCount_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  intro k _; simp [SignedPerm.isNegative_iff, SignedPerm.permEmbedHom_sign]

private lemma eq_permEmbedHom_of_negStat_eq_zero {m : ℕ} {σ : SignedPerm m}
    (h : negStat σ = 0) : σ = SignedPerm.permEmbedHom m σ.perm := by
  rw [negStat_eq_negCount, SignedPerm.negCount_def, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff] at h
  refine SignedPerm.eq_of_forall_signedVal fun k ↦ ?_
  rw [SignedPerm.signedVal_permEmbedHom, SignedPerm.signedVal_def]
  have hnk : ¬ σ.IsNegative k := h (Finset.mem_univ k)
  rw [SignedPerm.isNegative_iff] at hnk; simp [hnk]

private lemma swapAbsVal_pos {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay) {w : ℤ} (hw : 0 < w) :
    0 < swapAbsVal ax ay w := by
  rw [swapAbsVal_def, Int.sign_eq_one_of_pos hw]; split_ifs <;> omega

end PrivateHelpers

section Observations

/-- Predicate asserting that every entry appearing in a signed cycle decomposition `cs` is
strictly positive. -/
def IsAllPosCycleDecomp (cs : List (List ℤ)) : Prop :=
  ∀ c ∈ cs, ∀ x ∈ c, 0 < x

lemma isAllPosCycleDecomp_def (cs : List (List ℤ)) :
    IsAllPosCycleDecomp cs = (∀ c ∈ cs, ∀ x ∈ c, 0 < x) := by rfl

@[simp, grind =] lemma isAllPosCycleDecomp_iff (cs : List (List ℤ)) :
    IsAllPosCycleDecomp cs ↔ ∀ c ∈ cs, ∀ x ∈ c, 0 < x := by rfl

private lemma isAllPosCycleDecomp_iff_flatten (cs : List (List ℤ)) :
    IsAllPosCycleDecomp cs ↔ ∀ x ∈ cs.flatten, 0 < x := by
  rw [isAllPosCycleDecomp_iff]
  exact ⟨fun h x hx ↦ let ⟨c, hc, hxc⟩ := List.mem_flatten.mp hx; h c hc x hxc,
    fun h c hc x hxc ↦ h x (List.mem_flatten.mpr ⟨c, hc, hxc⟩)⟩

private lemma isAllPosCycleDecomp_entryAt {cs : List (List ℤ)} (hpos : IsAllPosCycleDecomp cs)
    {p : ℕ × ℕ} (hp : p ∈ allPositions cs) : 0 < entryAt cs p :=
  (isAllPosCycleDecomp_iff_flatten cs).mp hpos _
    (by rw [← map_entryAt_allPositions]; exact List.mem_map_of_mem hp)

private lemma isAllPosCycleDecomp_cycleLast {n : ℕ} {cs : List (List ℤ)}
    (hcd : IsCycleDecomp n cs) (hpos : IsAllPosCycleDecomp cs) {j : ℕ} (hj : j < cs.length) :
    0 < cycleLast cs j := by
  have hp := mk_mem_allPositions hj (Nat.sub_lt (cycle_len_pos hcd hj) Nat.zero_lt_one)
  simpa [entryAt, cycleLast] using isAllPosCycleDecomp_entryAt hpos hp

private lemma isAllPosCycleDecomp_prevAtPos {n : ℕ} {cs : List (List ℤ)}
    (hcd : IsCycleDecomp n cs) (hpos : IsAllPosCycleDecomp cs) {p : ℕ × ℕ}
    (hp : p ∈ allPositions cs) : 0 < prevAtPos cs p := by
  obtain ⟨hi, hr⟩ := (mem_allPositions_iff cs p).mp hp
  have hlen := cycle_len_pos hcd hi
  dsimp only [prevAtPos]
  split_ifs with h0
  · exact isAllPosCycleDecomp_entryAt hpos
      (mk_mem_allPositions hi (Nat.sub_lt hlen Nat.zero_lt_one))
  · exact isAllPosCycleDecomp_entryAt hpos (mk_mem_allPositions hi (r := p.2 - 1) (by omega))

private lemma isAllPosCycleDecomp_swapEntries {cs : List (List ℤ)} (hpos : IsAllPosCycleDecomp cs)
    {ax ay : ℕ} (hax : 1 ≤ ax) (hay : 1 ≤ ay) :
    IsAllPosCycleDecomp (swapEntries cs ax ay) := by
  rw [isAllPosCycleDecomp_iff_flatten, flatten_swapEntries]
  intro x hx; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
  exact swapAbsVal_pos hax hay ((isAllPosCycleDecomp_iff_flatten cs).mp hpos w hw)

private lemma isAllPosCycleDecomp_alg1While2WithPairs {n j fuel : ℕ} {π : SignedPerm (n + 1)}
    {cs : List (List ℤ)} (hpos : IsAllPosCycleDecomp cs) (ax ay : ℕ) :
    IsAllPosCycleDecomp (alg1While2WithPairs n π j fuel cs ax ay).1 := by
  rw [fst_alg1While2WithPairs_eq_foldl]
  have hbds : ∀ q ∈ (alg1While2WithPairs n π j fuel cs ax ay).2,
      (1 ≤ q.1 ∧ q.1 ≤ n) ∧ (1 ≤ q.2 ∧ q.2 ≤ n) ∧ (q.1 + 1 = q.2 ∨ q.2 + 1 = q.1) :=
    fun _ hq ↦ mem_pairs_alg1While2WithPairs_bounds hq
  generalize (alg1While2WithPairs n π j fuel cs ax ay).2 = pairs at hbds ⊢
  induction pairs generalizing cs with
  | nil => exact hpos
  | cons q _ ih =>
    obtain ⟨hq1, hq2, _⟩ := hbds q List.mem_cons_self
    exact ih (isAllPosCycleDecomp_swapEntries hpos hq1.1 hq2.1)
      fun r hr ↦ hbds r (List.mem_cons_of_mem q hr)

private lemma isAllPosCycleDecomp_alg1While1 {n j fuel : ℕ} {π : SignedPerm (n + 1)} {ε : ℤ}
    {cs : List (List ℤ)} (hpos : IsAllPosCycleDecomp cs) :
    IsAllPosCycleDecomp (alg1While1 n π j ε fuel cs) := by
  induction fuel generalizing cs with
  | zero => exact hpos
  | succ _ ih =>
    rw [alg1While1]; split_ifs
    exacts [ih (isAllPosCycleDecomp_alg1While2WithPairs hpos _ _), hpos]

private lemma isAllPosCycleDecomp_mem_alg1While1Steps {n j fuel : ℕ} {π : SignedPerm (n + 1)}
    {ε : ℤ} {cs : List (List ℤ)} (hpos : IsAllPosCycleDecomp cs) :
    ∀ c ∈ (alg1While1Steps n π j ε fuel cs).map Prod.fst, IsAllPosCycleDecomp c := by
  induction fuel generalizing cs with
  | zero => simp [alg1While1Steps]
  | succ _ ih =>
    intro c hc; rw [alg1While1Steps] at hc; split_ifs at hc
    · rcases List.mem_cons.mp (List.map_cons ▸ hc) with rfl | hc'
      · exact hpos
      · exact ih (isAllPosCycleDecomp_alg1While2WithPairs hpos _ _) c hc'
    · simp at hc

private lemma isAllPosCycleDecomp_alg1ForStep {n j : ℕ} {π : SignedPerm (n + 1)}
    {cs : List (List ℤ)} (hpos : IsAllPosCycleDecomp cs) :
    IsAllPosCycleDecomp (alg1ForStep n π j cs) := by
  dsimp only [alg1ForStep]; split_ifs; exacts [isAllPosCycleDecomp_alg1While1 hpos, hpos]

/-- Positive embedding of a cyclic unsigned permutation lies in $\mathfrak{C}_{B, n + 1}^+$. -/
theorem permEmbedHom_mem_cyclicSignedPermsPos {n : ℕ} {ω : Equiv.Perm (Fin (n + 1))}
    (hω : ω ∈ cyclicPerms (n + 1)) :
    SignedPerm.permEmbedHom (n + 1) ω ∈ cyclicSignedPermsPos n := by
  rw [mem_cyclicSignedPermsPos_iff, isCyclicSignedPerm_iff, SignedPerm.permEmbedHom_perm]
  exact ⟨(mem_cyclicPerms_iff ω).mp hω,
    by simp [SignedPerm.isNegative_iff, SignedPerm.permEmbedHom_sign]⟩

/-- Every entry of the initial cycle decomposition `alg1InitCycles` on a positively embedded
permutation is strictly positive (`\label{obs:reduction1}`, `main.tex:1155-1159`). -/
theorem isAllPosCycleDecomp_alg1InitCycles (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) :
    IsAllPosCycleDecomp (alg1InitCycles n (SignedPerm.permEmbedHom (n + 1) ω)) := by
  rw [isAllPosCycleDecomp_iff_flatten, alg1InitCycles, flatten_ltrMaximaSplit]
  intro z hz
  obtain ⟨x, _, rfl⟩ := (mem_cycleFrom_iff _ _ z).mp (List.mem_of_mem_dropLast hz)
  rw [signedEntry, SignedPerm.signedVal_permEmbedHom]; omega

/-- Every cycle decomposition at the start of any `for`-loop iteration of Algorithm 1 on a
positively embedded permutation has strictly positive entries (`\label{obs:reduction1}`). -/
theorem isAllPosCycleDecomp_alg1StartOfFor (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) (j : ℕ) :
    IsAllPosCycleDecomp (alg1StartOfFor n (SignedPerm.permEmbedHom (n + 1) ω) j) := by
  induction j with
  | zero => exact isAllPosCycleDecomp_alg1InitCycles n ω
  | succ j ih =>
    rw [show alg1StartOfFor n (SignedPerm.permEmbedHom (n + 1) ω) (j + 1) =
        alg1ForStep n (SignedPerm.permEmbedHom (n + 1) ω) j
          (alg1StartOfFor n (SignedPerm.permEmbedHom (n + 1) ω) j) by
      simp [alg1StartOfFor, List.range_succ, List.foldl_append]]
    exact isAllPosCycleDecomp_alg1ForStep ih

/-- Every intermediate `while`-loop cycle decomposition encountered by Algorithm 1 on a positively
embedded permutation has strictly positive entries (`\label{obs:reduction1}`). -/
theorem isAllPosCycleDecomp_mem_alg1IterStates (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) (j : ℕ)
    {cs : List (List ℤ)}
    (hcs : cs ∈ alg1IterStates n (SignedPerm.permEmbedHom (n + 1) ω) j
      (alg1StartOfFor n (SignedPerm.permEmbedHom (n + 1) ω) j)) :
    IsAllPosCycleDecomp cs := by
  have h0 := isAllPosCycleDecomp_alg1StartOfFor n ω j
  dsimp only [alg1IterStates] at hcs; split_ifs at hcs
  · rcases List.mem_append.mp hcs with h1 | h2
    · exact isAllPosCycleDecomp_mem_alg1While1Steps h0 cs h1
    · rw [List.mem_singleton.mp h2]; exact isAllPosCycleDecomp_alg1While1 h0
  · rw [List.mem_singleton.mp hcs]; exact h0

/-- The final cycle decomposition `alg1Cycles` of Algorithm 1 on a positively embedded permutation
has strictly positive entries (`\label{obs:reduction1}`). -/
theorem isAllPosCycleDecomp_alg1Cycles (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) :
    IsAllPosCycleDecomp (alg1Cycles n (SignedPerm.permEmbedHom (n + 1) ω)) :=
  isAllPosCycleDecomp_alg1StartOfFor n ω
    (alg1InitCycles n (SignedPerm.permEmbedHom (n + 1) ω)).length

/-- Observation 1 (`\label{obs:reduction1}`, `main.tex:1157-1159`): on
$\pi \in \mathfrak{C}_{S, n + 1}$, neither $\pi$ nor $\phi(\pi)$ has a descent at $0$, so
$\Phi(\pi) = \phi(\pi)$, $\mathrm{neg}(\phi(\pi)) = 0$, and $\phi(\pi)$ lies in the unsigned
subgroup $S_n \hookrightarrow B_n$. -/
theorem obs_reduction1 {n : ℕ} {ω : Equiv.Perm (Fin (n + 1))} (hω : ω ∈ cyclicPerms (n + 1)) :
    let π := SignedPerm.permEmbedHom (n + 1) ω
    0 ∉ descentSet π ∧ 0 ∉ descentSet (phi n π) ∧ Phi n π = phi n π ∧
      negStat (phi n π) = 0 ∧ phi n π = SignedPerm.permEmbedHom n (phi n π).perm := by
  intro π; have hπ := permEmbedHom_mem_cyclicSignedPermsPos hω
  have h0_pi : 0 ∉ descentSet π := fun h0 ↦
    let ⟨⟨h1, _⟩, _⟩ := (mem_descentSet_permEmbedHom_iff ω 0).mp h0; by omega
  have hneg : negStat (phi n π) = 0 :=
    (negStat_phi_eq hπ).trans (negStat_permEmbedHom_eq_zero ω)
  have hembed : phi n π = SignedPerm.permEmbedHom n (phi n π).perm :=
    eq_permEmbedHom_of_negStat_eq_zero hneg
  have h0_phi : 0 ∉ descentSet (phi n π) := fun h0 ↦ by
    rw [hembed] at h0; obtain ⟨⟨h1, _⟩, _⟩ := (mem_descentSet_permEmbedHom_iff _ 0).mp h0; omega
  exact ⟨h0_pi, h0_phi,
    by rw [Phi_of_mem_pos hπ, ite_f (by rw [mem_desSymmDiff_iff]; tauto)], hneg, hembed⟩

/-- Observation 2 (`main.tex:1163-1165`): for an unsigned cyclic permutation
$\pi \in \mathfrak{C}_{S, n + 1}$ and any state `cs` in iteration `j` of Algorithm 1, the swap
predicate $P_{\pi, \sigma}(|z|, |z + \epsilon|)$ holds precisely when $z + \epsilon \in [n]$,
$\pi(z) > \pi(z + \epsilon)$, and $\sigma(z) < \sigma(z + \epsilon)$. -/
theorem obs_reduction2 {n j : ℕ} {ω : Equiv.Perm (Fin (n + 1))} (hω : ω ∈ cyclicPerms (n + 1))
    (hj : j < (alg1InitCycles n (SignedPerm.permEmbedHom (n + 1) ω)).length)
    {cs : List (List ℤ)}
    (hcs : cs ∈ alg1IterStates n (SignedPerm.permEmbedHom (n + 1) ω) j
      (alg1StartOfFor n (SignedPerm.permEmbedHom (n + 1) ω) j))
    {ε : ℤ} (hε : ε = -1 ∨ ε = 1) :
    let π := SignedPerm.permEmbedHom (n + 1) ω
    let z := cycleLast cs j
    let σ := cycleDecompToSignedPerm n cs
    swapPred n π σ z.natAbs (z + ε).natAbs = true ↔
      (1 ≤ z + ε ∧ z + ε ≤ n) ∧
      evalSigned π (z + ε).natAbs < evalSigned π z.natAbs ∧
      evalSigned σ z.natAbs < evalSigned σ (z + ε).natAbs := by
  intro π z σ
  obtain ⟨⟨_, hop, _⟩, _⟩ := orderProperties_and_swapProperties_alg1IterStates
    (permEmbedHom_mem_cyclicSignedPermsPos hω) hj hcs
  have hj_cs : j < cs.length := hop.length_eq ▸ hj
  have hz_pos : 0 < z := isAllPosCycleDecomp_cycleLast hop.isCycleDecomp
    (isAllPosCycleDecomp_mem_alg1IterStates n ω j hcs) hj_cs
  have hz_bds : 1 ≤ z.natAbs ∧ z.natAbs ≤ n := by
    have hp := mk_mem_allPositions hj_cs (Nat.sub_lt (cycle_len_pos hop.isCycleDecomp hj_cs)
      Nat.zero_lt_one)
    simpa [entryAt, cycleLast, z] using entryAt_natAbs_bds hop.isCycleDecomp hp
  constructor
  · intro hsp
    obtain ⟨_, hbds, _⟩ := (swapPred_eq_true_iff _ _ _ _ _).mp hsp
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hpi_lt, hsig_lt, _⟩ :=
      alg1While2WithPairs_chain hop hsp (cycle_len_le hop.isCycleDecomp j)
    exact ⟨by rcases hε with rfl | rfl <;> omega, hpi_lt, hsig_lt⟩
  · rintro ⟨hze_bds, hpi_lt, hsig_lt⟩
    rw [swapPred_eq_true_iff]
    refine ⟨by rcases hε with rfl | rfl <;> omega, by rcases hε with rfl | rfl <;> omega, ?_⟩
    rw [mem_desSymmDiff_iff]
    rcases hε with rfl | rfl
    · have hmin : min z.natAbs (z + -1).natAbs = (z + -1).natAbs := by omega
      have hsucc : (z + -1).natAbs + 1 = z.natAbs := by omega
      rw [hmin, mem_descentSet_iff, mem_descentSet_iff, hsucc]
      simp only [show (z + -1).natAbs < n by omega, show (z + -1).natAbs < n + 1 by omega, true_and]
      exact ⟨fun h ↦ absurd h (lt_asymm hpi_lt), fun h ↦ absurd hsig_lt h⟩
    · have hmin : min z.natAbs (z + 1).natAbs = z.natAbs := by omega
      have hsucc : z.natAbs + 1 = (z + 1).natAbs := by omega
      rw [hmin, mem_descentSet_iff, mem_descentSet_iff, hsucc]
      simp only [show z.natAbs < n by omega, show z.natAbs < n + 1 by omega, true_and]
      exact ⟨fun _ h ↦ lt_asymm hsig_lt h, fun _ ↦ hpi_lt⟩

/-- Observation 3 (`main.tex:1169-1171`): on an unsigned cyclic permutation
$\pi \in \mathfrak{C}_{S, n + 1}$, all entries and predecessors are positive, so the inner `while`
loop of Algorithm 1 terminates at step `t` precisely when either the first entry of cycle `j` is
swapped (`px.2 = 0`) or the preceding entries differ by more than $1$. -/
theorem obs_reduction3 {n j : ℕ} {ω : Equiv.Perm (Fin (n + 1))} (hω : ω ∈ cyclicPerms (n + 1))
    (hj : j < (alg1InitCycles n (SignedPerm.permEmbedHom (n + 1) ω)).length)
    {cs : List (List ℤ)}
    (hcs : cs ∈ (alg1IterStates n (SignedPerm.permEmbedHom (n + 1) ω) j
      (alg1StartOfFor n (SignedPerm.permEmbedHom (n + 1) ω) j)).dropLast) :
    let π := SignedPerm.permEmbedHom (n + 1) ω
    let cs₀ := alg1StartOfFor n π j
    let ε := alg1ChooseEps n π cs₀ (cycleLast cs₀ j)
    let z := cycleLast cs j
    let lj := (cs.getD j []).length
    let res := alg1While2WithPairs n π j n cs z.natAbs (z + ε).natAbs
    ∃ k r₀ s : ℕ, j < k ∧ k < cs.length ∧ IsNonLastPos cs (k, r₀) ∧
      (entryAt cs (k, r₀)).natAbs = (z + ε).natAbs ∧ 1 ≤ s ∧ s ≤ lj ∧ s ≤ r₀ + 1 ∧
      res.2 = (List.range s).map (fun t ↦
        ((entryAt cs (j, lj - 1 - t)).natAbs, (entryAt cs (k, r₀ - t)).natAbs)) ∧
      (∀ t < s, let px := (j, lj - 1 - t); let py := (k, r₀ - t)
        0 < prevAtPos cs px ∧ 0 < prevAtPos cs py ∧
        (t + 1 = s ↔ px.2 = 0 ∨ 1 < |prevAtPos cs px - prevAtPos cs py|)) := by
  intro π cs₀ ε z lj res
  have hcs_mem := List.mem_of_mem_dropLast hcs
  obtain ⟨⟨_, hop, _⟩, _⟩ := orderProperties_and_swapProperties_alg1IterStates
    (permEmbedHom_mem_cyclicSignedPermsPos hω) hj hcs_mem
  have hpos := isAllPosCycleDecomp_mem_alg1IterStates n ω j hcs_mem
  obtain ⟨k, r₀, s, hjk, hk, hnl, hay, hs1, hs_lj, hs_r0, hpairs, hterm⟩ :=
    alg1While2_continued_swaps hop (mem_dropLast_alg1IterStates_swapPred hcs)
  have hr0_lt : r₀ + 1 < (cs.getD k []).length := hnl.2
  refine ⟨k, r₀, s, hjk, hk, hnl, hay, hs1, hs_lj, hs_r0, hpairs, fun t ht ↦ ?_⟩
  dsimp only
  have hj_cs : j < cs.length := hop.length_eq ▸ hj
  have hpx_mem : (j, lj - 1 - t) ∈ allPositions cs := mk_mem_allPositions hj_cs (by omega)
  have hpy_mem : (k, r₀ - t) ∈ allPositions cs := mk_mem_allPositions hk (by omega)
  have hx_pos := isAllPosCycleDecomp_entryAt hpos hpx_mem
  have hy_pos := isAllPosCycleDecomp_entryAt hpos hpy_mem
  have hprev_x_pos := isAllPosCycleDecomp_prevAtPos hop.isCycleDecomp hpos hpx_mem
  have hprev_y_pos := isAllPosCycleDecomp_prevAtPos hop.isCycleDecomp hpos hpy_mem
  have hprev_ne : prevAtPos cs (j, lj - 1 - t) ≠ prevAtPos cs (k, r₀ - t) := by
    intro heq
    have hlj_pos := cycle_len_pos hop.isCycleDecomp hj_cs
    have hlk_pos := cycle_len_pos hop.isCycleDecomp hk
    have hpx' : (if lj - 1 - t = 0 then (j, lj - 1) else (j, lj - 1 - t - 1)) ∈ allPositions cs :=
      by split_ifs <;> exact mk_mem_allPositions hj_cs (by omega)
    have hpy' : (if r₀ - t = 0 then (k, (cs.getD k []).length - 1) else (k, r₀ - t - 1)) ∈
        allPositions cs := by split_ifs <;> exact mk_mem_allPositions hk (by omega)
    have heq' : entryAt cs (if lj - 1 - t = 0 then (j, lj - 1) else (j, lj - 1 - t - 1)) =
        entryAt cs (if r₀ - t = 0 then (k, (cs.getD k []).length - 1) else (k, r₀ - t - 1)) := by
      dsimp only [prevAtPos] at heq; split_ifs at heq ⊢ <;> exact heq
    have hfst := congrArg Prod.fst (inj_pos_of_natAbs_eq' hop.isCycleDecomp hpx' hpy'
      (congrArg Int.natAbs heq'))
    split_ifs at hfst <;> omega
  refine ⟨hprev_x_pos, hprev_y_pos, (hterm t ht).trans ?_⟩
  have hsgn : (entryAt cs (j, (cs.getD j []).length - 1 - t)).sign =
      (entryAt cs (k, r₀ - t)).sign := by
    rw [Int.sign_eq_one_of_pos hx_pos, Int.sign_eq_one_of_pos hy_pos]
  dsimp only [lj] at hprev_x_pos hprev_y_pos hprev_ne ⊢
  rw [hsgn]; simp only [ne_eq, not_true_eq_false, false_or]
  refine or_congr_right ?_
  have h1 := Int.natAbs_of_nonneg hprev_x_pos.le
  have h2 := Int.natAbs_of_nonneg hprev_y_pos.le
  rw [lt_abs]; omega

end Observations

section Algorithm3Defs

private def liftCycles (cs : List (List ℕ)) : List (List ℤ) :=
  cs.map (List.map (Nat.cast : ℕ → ℤ))

private def evalUnsigned {m : ℕ} (ω : Equiv.Perm (Fin m)) (i : ℕ) : ℕ :=
  if h : 1 ≤ i ∧ i ≤ m then (ω ⟨i - 1, by omega⟩).val + 1 else 0

private def natAllPositions (cs : List (List ℕ)) : List (ℕ × ℕ) :=
  (List.range cs.length).flatMap fun j ↦
    (List.range (cs.getD j []).length).map fun r ↦ (j, r)

private def natEntryAt (cs : List (List ℕ)) (p : ℕ × ℕ) : ℕ :=
  (cs.getD p.1 []).getD p.2 0

private def natNextAtPos (cs : List (List ℕ)) (p : ℕ × ℕ) : ℕ :=
  let c := cs.getD p.1 []
  c.getD (p.2 + 1) (c.getD 0 0)

private def natPrevAtPos (cs : List (List ℕ)) (p : ℕ × ℕ) : ℕ :=
  let c := cs.getD p.1 []
  if p.2 = 0 then c.getD (c.length - 1) 0 else c.getD (p.2 - 1) 0

private def natCycleHead (cs : List (List ℕ)) (j : ℕ) : ℕ :=
  (cs.getD j []).getD 0 0

private def natCycleLast (cs : List (List ℕ)) (j : ℕ) : ℕ :=
  let c := cs.getD j []
  c.getD (c.length - 1) 0

private def natFindPos? (cs : List (List ℕ)) (a : ℕ) : Option (ℕ × ℕ) :=
  (natAllPositions cs).find? fun p ↦ decide (natEntryAt cs p = a)

private def natCycleNextVal (cs : List (List ℕ)) (a : ℕ) : ℕ :=
  match natFindPos? cs a with
  | some p => natNextAtPos cs p
  | none => 0

private def natSingleCycleWithLastMax {n : ℕ} (ω : Equiv.Perm (Fin (n + 1))) : List ℕ :=
  (List.range (orbitLen ω (ω (Fin.last n)))).map fun t ↦ ((ω ^ t) (ω (Fin.last n))).val + 1

private def natSplitLtrAux (curHead : ℕ) (curRev : List ℕ) : List ℕ → List (List ℕ)
  | [] => [curHead :: curRev.reverse]
  | y :: ys =>
    if curHead < y then (curHead :: curRev.reverse) :: natSplitLtrAux y [] ys
    else natSplitLtrAux curHead (y :: curRev) ys

private def natLtrMaximaSplit : List ℕ → List (List ℕ)
  | [] => []
  | x :: xs => natSplitLtrAux x [] xs

/-- Unsigned swap of entries `x` and `y` throughout a cycle decomposition `cs : List (List ℕ)`
(line `\ref{line:swap}`, `main.tex:1193`). -/
def elizaldeSwapEntries (cs : List (List ℕ)) (x y : ℕ) : List (List ℕ) :=
  cs.map (List.map fun w ↦ if w = x then y else if w = y then x else w)

lemma elizaldeSwapEntries_def (cs : List (List ℕ)) (x y : ℕ) :
    elizaldeSwapEntries cs x y =
      cs.map (List.map fun w ↦ if w = x then y else if w = y then x else w) := by rfl

/-- Convert an unsigned cycle decomposition `cs : List (List ℕ)` of `{1, ..., n}` into a
permutation in `Equiv.Perm (Fin n)` (returning `1` if `cs` does not define a valid permutation). -/
def elizaldeCycleToPerm (n : ℕ) (cs : List (List ℕ)) : Equiv.Perm (Fin n) :=
  let v : Fin n → ℕ := fun i ↦ natCycleNextVal cs (i.val + 1)
  if h : ∀ i : Fin n, 1 ≤ v i ∧ v i ≤ n ∧ ∀ j : Fin n, v i = v j → i = j then
    let toF : Fin n → Fin n := fun i ↦ ⟨v i - 1, by have := (h i).1; have := (h i).2.1; omega⟩
    have hto_inj : Function.Injective toF := fun i j hij ↦ by
      have := (h i).1; have := (h j).1
      have hv : v i - 1 = v j - 1 := congrArg Fin.val hij
      exact (h i).2.2 j (by omega)
    let invF : Fin n → Fin n := fun k ↦
      match (List.finRange n).find? fun j ↦ decide (toF j = k) with
      | some j => j
      | none => k
    have hleft : Function.LeftInverse invF toF := fun i ↦ by
      dsimp only [invF]
      cases hfind : (List.finRange n).find? fun j ↦ decide (toF j = toF i) with
      | none =>
        have hall := List.find?_eq_none.mp hfind i (List.mem_finRange i)
        simp at hall
      | some j => exact hto_inj (by simpa using List.find?_some hfind)
    have hright : Function.RightInverse invF toF := fun k ↦ by
      obtain ⟨i, rfl⟩ := Finite.injective_iff_surjective.mp hto_inj k
      exact congrArg toF (hleft i)
    ⟨toF, invF, hleft, hright⟩
  else 1

/-- Initial unsigned cycle decomposition of Algorithm 3 (`main.tex:1180-1182`): express `ω` in
single-cycle notation ending with `n + 1`, drop `n + 1`, and split at strict left-to-right maxima.
-/
def elizaldeInitCycles (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) : List (List ℕ) :=
  natLtrMaximaSplit (natSingleCycleWithLastMax ω).dropLast

private def elizaldeCond (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) (σ : Equiv.Perm (Fin n))
    (z y : ℕ) : Bool :=
  decide ((1 ≤ y ∧ y ≤ n) ∧
    evalUnsigned ω y < evalUnsigned ω z ∧ evalUnsigned σ z < evalUnsigned σ y)

private def elizaldeChooseDir (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) (cs : List (List ℕ))
    (z : ℕ) : Bool :=
  let σ := elizaldeCycleToPerm n cs
  let pm := elizaldeCond n ω σ z (z - 1)
  let pp := elizaldeCond n ω σ z (z + 1)
  if pm && pp then decide (evalUnsigned ω (z - 1) < evalUnsigned ω (z + 1)) else pp

/-- Inner loop (`\ref{line:swap}`, `main.tex:1191-1198`) of Algorithm 3: swap `x` and `y` in `cs`,
and continue on the respectively preceding entries iff neither was the first element of cycle `j`
and the preceding entries differ by $1$. -/
def elizaldeWhile2 (j : ℕ) : ℕ → List (List ℕ) → ℕ → ℕ → List (List ℕ)
  | 0, cs, _, _ => cs
  | fuel + 1, cs, x, y =>
    let first := natCycleHead cs j
    let px? := natFindPos? cs x
    let py? := natFindPos? cs y
    let cs1 := elizaldeSwapEntries cs x y
    if x = first ∨ y = first then cs1
    else match px?, py? with
      | some px, some py =>
        let nextX := natPrevAtPos cs1 px
        let nextY := natPrevAtPos cs1 py
        if nextX + 1 = nextY ∨ nextY + 1 = nextX then elizaldeWhile2 j fuel cs1 nextX nextY
        else cs1
      | _, _ => cs1

/-- Outer `while` loop (`main.tex:1189-1200`) of Algorithm 3, with `inc = true` encoding
$\epsilon = 1$ ($y = z + 1$) and `inc = false` encoding $\epsilon = -1$ ($y = z - 1$). -/
def elizaldeWhile1 (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) (j : ℕ) (inc : Bool) :
    ℕ → List (List ℕ) → List (List ℕ)
  | 0, cs => cs
  | fuel + 1, cs =>
    let z := natCycleLast cs j
    let y := if inc then z + 1 else z - 1
    if elizaldeCond n ω (elizaldeCycleToPerm n cs) z y then
      elizaldeWhile1 n ω j inc fuel (elizaldeWhile2 j n cs z y)
    else cs

/-- Single `for`-loop iteration `j` (`main.tex:1183-1202`) of Algorithm 3. -/
def elizaldeForStep (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) (j : ℕ)
    (cs : List (List ℕ)) : List (List ℕ) :=
  let z := natCycleLast cs j
  let σ := elizaldeCycleToPerm n cs
  let pm := elizaldeCond n ω σ z (z - 1)
  let pp := elizaldeCond n ω σ z (z + 1)
  if pm || pp then elizaldeWhile1 n ω j (elizaldeChooseDir n ω cs z) n cs else cs

/-- Run all `for`-loop iterations of Algorithm 3 (`main.tex:1183-1202`). -/
def elizaldeCycles (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) : List (List ℕ) :=
  let init := elizaldeInitCycles n ω
  (List.range init.length).foldl (fun cs j ↦ elizaldeForStep n ω j cs) init

lemma elizaldeCycles_def (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) :
    elizaldeCycles n ω =
      let init := elizaldeInitCycles n ω
      (List.range init.length).foldl (fun cs j ↦ elizaldeForStep n ω j cs) init := by rfl

/-- Elizalde's bijection $\phi : \mathfrak{C}_{S, n + 1} \to S_n$ defined directly by unsigned
Algorithm 3 (`\label{algorithm3}`, `main.tex:1176-1204`). -/
def elizaldePhi (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  elizaldeCycleToPerm n (elizaldeCycles n ω)

lemma elizaldePhi_def (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) :
    elizaldePhi n ω = elizaldeCycleToPerm n (elizaldeCycles n ω) := by rfl

end Algorithm3Defs

section LiftingAlgorithm3

private lemma evalSigned_permEmbedHom_eq_evalUnsigned {m : ℕ} (ω : Equiv.Perm (Fin m)) (i : ℕ) :
    evalSigned (SignedPerm.permEmbedHom m ω) i = (evalUnsigned ω i : ℤ) := by
  rw [evalSigned_def, evalUnsigned]; split_ifs
  · rw [SignedPerm.signedVal_permEmbedHom]; rfl
  · rfl

private lemma getD_map_eq {α β : Type*} (l : List α) (f : α → β) (i : ℕ) (d : α) :
    (l.map f).getD i (f d) = f (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> rfl

private lemma getD_liftCycles (cs : List (List ℕ)) (j : ℕ) :
    (liftCycles cs).getD j [] = (cs.getD j []).map (Nat.cast : ℕ → ℤ) := by
  simpa [liftCycles] using getD_map_eq cs (List.map (Nat.cast : ℕ → ℤ)) j []

private lemma allPositions_liftCycles (cs : List (List ℕ)) :
    allPositions (liftCycles cs) = natAllPositions cs := by
  simp only [allPositions, natAllPositions, liftCycles, List.length_map]
  refine List.flatMap_congr fun j _ ↦ ?_
  rw [← liftCycles, getD_liftCycles, List.length_map]

private lemma entryAt_liftCycles (cs : List (List ℕ)) (p : ℕ × ℕ) :
    entryAt (liftCycles cs) p = (natEntryAt cs p : ℤ) := by
  simp only [entryAt, natEntryAt, getD_liftCycles]
  simpa using getD_map_eq (cs.getD p.1 []) (Nat.cast : ℕ → ℤ) p.2 0

private lemma nextAtPos_liftCycles (cs : List (List ℕ)) (p : ℕ × ℕ) :
    nextAtPos (liftCycles cs) p = (natNextAtPos cs p : ℤ) := by
  simp only [nextAtPos, natNextAtPos, getD_liftCycles]
  have h0 := getD_map_eq (cs.getD p.1 []) (Nat.cast : ℕ → ℤ) 0 0
  simp only [Nat.cast_zero] at h0
  rw [h0]
  exact getD_map_eq (cs.getD p.1 []) (Nat.cast : ℕ → ℤ) (p.2 + 1) _

private lemma prevAtPos_liftCycles (cs : List (List ℕ)) (p : ℕ × ℕ) :
    prevAtPos (liftCycles cs) p = (natPrevAtPos cs p : ℤ) := by
  simp only [prevAtPos, natPrevAtPos, getD_liftCycles, List.length_map]
  split_ifs
  · simpa using getD_map_eq (cs.getD p.1 []) (Nat.cast : ℕ → ℤ) ((cs.getD p.1 []).length - 1) 0
  · simpa using getD_map_eq (cs.getD p.1 []) (Nat.cast : ℕ → ℤ) (p.2 - 1) 0

private lemma cycleLast_liftCycles (cs : List (List ℕ)) (j : ℕ) :
    cycleLast (liftCycles cs) j = (natCycleLast cs j : ℤ) := by
  simp only [cycleLast, natCycleLast, getD_liftCycles, List.length_map]
  simpa using getD_map_eq (cs.getD j []) (Nat.cast : ℕ → ℤ) ((cs.getD j []).length - 1) 0

private lemma findPos?_liftCycles (cs : List (List ℕ)) (a : ℕ) :
    findPos? (liftCycles cs) a = natFindPos? cs a := by
  simp only [findPos?, natFindPos?, allPositions_liftCycles, entryAt_liftCycles, Int.natAbs_natCast]

private lemma cycleNextVal_liftCycles (cs : List (List ℕ)) (a : ℕ) :
    cycleNextVal (liftCycles cs) a = (natCycleNextVal cs a : ℤ) := by
  simp only [cycleNextVal, natCycleNextVal, findPos?_liftCycles]
  cases natFindPos? cs a with
  | none => rfl
  | some p => exact nextAtPos_liftCycles cs p

private lemma liftCycles_elizaldeSwapEntries {cs : List (List ℕ)}
    (hpos : IsAllPosCycleDecomp (liftCycles cs)) (x y : ℕ) :
    liftCycles (elizaldeSwapEntries cs x y) = swapEntries (liftCycles cs) x y := by
  simp only [liftCycles, elizaldeSwapEntries_def, swapEntries_def, List.map_map]
  refine List.map_congr_left fun c hc ↦ ?_
  simp only [Function.comp_apply, List.map_map]
  refine List.map_congr_left fun w hw ↦ ?_
  have hw_pos : 0 < (w : ℤ) :=
    hpos (c.map (Nat.cast : ℕ → ℤ)) (List.mem_map_of_mem hc) (w : ℤ) (List.mem_map_of_mem hw)
  simp only [Function.comp_apply, swapAbsVal_def, Int.natAbs_natCast,
    Int.sign_eq_one_of_pos hw_pos, one_mul]
  split_ifs <;> rfl

private lemma permEmbedHom_elizaldeCycleToPerm {n : ℕ} {cs : List (List ℕ)}
    (hcd : IsCycleDecomp n (liftCycles cs)) :
    SignedPerm.permEmbedHom n (elizaldeCycleToPerm n cs) =
      cycleDecompToSignedPerm n (liftCycles cs) := by
  set v : Fin n → ℕ := fun i ↦ natCycleNextVal cs (i.val + 1)
  have hv_eq : ∀ i : Fin n, (cycleDecompToSignedPerm n (liftCycles cs)).signedVal i = (v i : ℤ) :=
    fun i ↦ by rw [signedVal_cycleDecompToSignedPerm hcd, cycleNextVal_liftCycles]
  have hv_ok : ∀ i : Fin n, 1 ≤ v i ∧ v i ≤ n ∧ ∀ j : Fin n, v i = v j → i = j := fun i ↦ by
    have hna : ((cycleDecompToSignedPerm n (liftCycles cs)).signedVal i).natAbs = v i := by
      rw [hv_eq, Int.natAbs_natCast]
    rw [SignedPerm.natAbs_signedVal] at hna
    refine ⟨by omega, by omega, fun j hij ↦ ?_⟩
    have hnj : ((cycleDecompToSignedPerm n (liftCycles cs)).signedVal j).natAbs = v j := by
      rw [hv_eq, Int.natAbs_natCast]
    rw [SignedPerm.natAbs_signedVal] at hnj
    exact (cycleDecompToSignedPerm n (liftCycles cs)).perm.injective (Fin.ext (by omega))
  refine SignedPerm.eq_of_forall_signedVal fun i ↦ ?_
  rw [hv_eq i, SignedPerm.signedVal_permEmbedHom, elizaldeCycleToPerm, dite_eq_left hv_ok]
  have hvi := (hv_ok i).1
  dsimp only [Equiv.coe_fn_mk, v] at hvi ⊢; omega

private lemma liftCycles_natSplitLtrAux (h : ℕ) (rev ys : List ℕ) :
    liftCycles (natSplitLtrAux h rev ys) =
      splitLtrAux (h : ℤ) (rev.map (Nat.cast : ℕ → ℤ)) (ys.map (Nat.cast : ℕ → ℤ)) := by
  induction ys generalizing h rev with
  | nil => simp [natSplitLtrAux, splitLtrAux, liftCycles, List.map_reverse]
  | cons y ys ih =>
    simp only [natSplitLtrAux, List.map_cons, splitLtrAux]
    by_cases hlt : h < y
    · rw [ite_t hlt, ite_t (Int.ofNat_lt.mpr hlt)]
      simp only [liftCycles, List.map_cons, List.map_reverse]
      exact congrArg (_ :: ·) (ih y [])
    · rw [ite_f hlt, ite_f (by omega)]; exact ih h (y :: rev)

private lemma liftCycles_elizaldeInitCycles (n : ℕ) (ω : Equiv.Perm (Fin (n + 1))) :
    liftCycles (elizaldeInitCycles n ω) =
      alg1InitCycles n (SignedPerm.permEmbedHom (n + 1) ω) := by
  have hsingle : (natSingleCycleWithLastMax ω).map (Nat.cast : ℕ → ℤ) =
      singleCycleWithLastMax (SignedPerm.permEmbedHom (n + 1) ω) := by
    simp only [natSingleCycleWithLastMax, singleCycleWithLastMax, cycleFrom,
      SignedPerm.permEmbedHom_perm, List.map_map]
    refine List.map_congr_left fun t _ ↦ ?_
    simp [signedEntry, SignedPerm.signedVal_permEmbedHom]
  have hdrop : (natSingleCycleWithLastMax ω).dropLast.map (Nat.cast : ℕ → ℤ) =
      (singleCycleWithLastMax (SignedPerm.permEmbedHom (n + 1) ω)).dropLast := by
    rw [← hsingle, List.map_dropLast]
  rw [elizaldeInitCycles, alg1InitCycles, ← hdrop]
  cases (natSingleCycleWithLastMax ω).dropLast with
  | nil => rfl
  | cons x xs => exact liftCycles_natSplitLtrAux x [] xs

private lemma elizaldeCond_eq_swapPred {n j : ℕ} {ω : Equiv.Perm (Fin (n + 1))}
    (hω : ω ∈ cyclicPerms (n + 1))
    (hj : j < (alg1InitCycles n (SignedPerm.permEmbedHom (n + 1) ω)).length)
    {cs : List (List ℕ)}
    (hcs : liftCycles cs ∈ alg1IterStates n (SignedPerm.permEmbedHom (n + 1) ω) j
      (alg1StartOfFor n (SignedPerm.permEmbedHom (n + 1) ω) j)) (inc : Bool) :
    let π := SignedPerm.permEmbedHom (n + 1) ω
    let ε : ℤ := if inc then 1 else -1
    let z := natCycleLast cs j
    let y := if inc then z + 1 else z - 1
    elizaldeCond n ω (elizaldeCycleToPerm n cs) z y =
      swapPred n π (cycleDecompToSignedPerm n (liftCycles cs))
        (cycleLast (liftCycles cs) j).natAbs (cycleLast (liftCycles cs) j + ε).natAbs := by
  intro π ε z y
  obtain ⟨⟨_, hop, _⟩, _⟩ := orderProperties_and_swapProperties_alg1IterStates
    (permEmbedHom_mem_cyclicSignedPermsPos hω) hj hcs
  have hz_pos : 0 < natCycleLast cs j := by
    have h := isAllPosCycleDecomp_cycleLast hop.isCycleDecomp
      (isAllPosCycleDecomp_mem_alg1IterStates n ω j hcs) (hop.length_eq ▸ hj)
    rw [cycleLast_liftCycles] at h; omega
  have hsig_eq := permEmbedHom_elizaldeCycleToPerm hop.isCycleDecomp
  have hred := obs_reduction2 hω hj hcs (by cases inc <;> simp [ε] : ε = -1 ∨ ε = 1)
  dsimp only at hred
  refine Bool.eq_iff_iff.mpr ?_
  rw [hred, elizaldeCond, decide_eq_true_eq, cycleLast_liftCycles]
  simp only [Int.natAbs_natCast, ← hsig_eq, evalSigned_permEmbedHom_eq_evalUnsigned, Int.ofNat_lt]
  cases inc
  · simp only [Bool.false_eq_true, ↓reduceIte, ε, y, z]
    by_cases hz2 : 2 ≤ natCycleLast cs j
    · rw [show ((natCycleLast cs j : ℤ) + -1).natAbs = natCycleLast cs j - 1 by omega]; omega
    · have hz1 : natCycleLast cs j = 1 := by omega
      rw [hz1]; simp
  · simp only [↓reduceIte, ε, y, z]
    rw [show ((natCycleLast cs j : ℤ) + 1).natAbs = natCycleLast cs j + 1 by omega]; omega

private lemma liftCycles_elizaldeWhile2 {n j : ℕ} {ω : Equiv.Perm (Fin (n + 1))}
    (hω : ω ∈ cyclicPerms (n + 1))
    (hj : j < (alg1InitCycles n (SignedPerm.permEmbedHom (n + 1) ω)).length)
    {cs : List (List ℕ)}
    (hcs : liftCycles cs ∈ (alg1IterStates n (SignedPerm.permEmbedHom (n + 1) ω) j
      (alg1StartOfFor n (SignedPerm.permEmbedHom (n + 1) ω) j)).dropLast)
    {inc : Bool}
    (hinc : (if inc then (1 : ℤ) else -1) =
      alg1ChooseEps n (SignedPerm.permEmbedHom (n + 1) ω)
        (alg1StartOfFor n (SignedPerm.permEmbedHom (n + 1) ω) j)
        (cycleLast (alg1StartOfFor n (SignedPerm.permEmbedHom (n + 1) ω) j) j)) :
    let π := SignedPerm.permEmbedHom (n + 1) ω
    let ε : ℤ := if inc then 1 else -1
    let z := natCycleLast cs j
    let y := if inc then z + 1 else z - 1
    liftCycles (elizaldeWhile2 j n cs z y) =
      alg1While2 n π j n (liftCycles cs)
        (cycleLast (liftCycles cs) j).natAbs (cycleLast (liftCycles cs) j + ε).natAbs := by
  intro π ε z y
  have hcs_mem := List.mem_of_mem_dropLast hcs
  have hsp : swapPred n π (cycleDecompToSignedPerm n (liftCycles cs))
      (cycleLast (liftCycles cs) j).natAbs (cycleLast (liftCycles cs) j + ε).natAbs = true := by
    dsimp only [ε]; rw [hinc]; exact mem_dropLast_alg1IterStates_swapPred hcs
  obtain ⟨⟨_, hop, _⟩, _⟩ := orderProperties_and_swapProperties_alg1IterStates
    (permEmbedHom_mem_cyclicSignedPermsPos hω) hj hcs_mem
  have hpos := isAllPosCycleDecomp_mem_alg1IterStates n ω j hcs_mem
  have hy_eq : (cycleLast (liftCycles cs) j + ε).natAbs = y := by
    have h1 := ((obs_reduction2 hω hj hcs_mem (by cases inc <;> simp [ε])).mp hsp).1
    rw [cycleLast_liftCycles] at h1 ⊢
    cases inc <;> simp only [Bool.false_eq_true, ↓reduceIte, ε, y] at h1 ⊢ <;> omega
  have hres_fold := fst_alg1While2WithPairs_eq_foldl n π j n (liftCycles cs)
    (cycleLast (liftCycles cs) j).natAbs (cycleLast (liftCycles cs) j + ε).natAbs
  obtain ⟨k, r₀, s, hjk, hk, hnl, hay, hs1, hs_lj, hs_r0, hpairs, hterm⟩ :=
    obs_reduction3 hω hj hcs
  dsimp only at hpairs hterm hay; rw [← hinc] at hpairs hay
  set lj := ((liftCycles cs).getD j []).length
  have hj_cs : j < (liftCycles cs).length := hop.length_eq ▸ hj
  have hr0_lt : r₀ + 1 < ((liftCycles cs).getD k []).length := hnl.2
  have hlj_le_n : lj ≤ n := cycle_len_le hop.isCycleDecomp j
  let pairAt : ℕ → ℕ × ℕ := fun t ↦ (natEntryAt cs (j, lj - 1 - t), natEntryAt cs (k, r₀ - t))
  have hpairs_eq : (alg1While2WithPairs n π j n (liftCycles cs)
      (cycleLast (liftCycles cs) j).natAbs (cycleLast (liftCycles cs) j + ε).natAbs).2 =
      (List.range s).map pairAt := by
    rw [hpairs]; exact List.map_congr_left fun t _ ↦ by simp [pairAt, entryAt_liftCycles]
  have hfold_lift : ∀ (l : List (ℕ × ℕ)) (c : List (List ℕ)), IsAllPosCycleDecomp (liftCycles c) →
      (∀ q ∈ l, 1 ≤ q.1 ∧ 1 ≤ q.2) →
      liftCycles (l.foldl (fun acc q ↦ elizaldeSwapEntries acc q.1 q.2) c) =
        l.foldl (fun acc q ↦ swapEntries acc q.1 q.2) (liftCycles c) := fun l ↦ by
    induction l with
    | nil => intro c _ _; rfl
    | cons q qs ih =>
      intro c hc hbds; obtain ⟨h1, h2⟩ := hbds q List.mem_cons_self
      rw [List.foldl_cons, List.foldl_cons, ← liftCycles_elizaldeSwapEntries hc q.1 q.2]
      exact ih _ (by
          rw [liftCycles_elizaldeSwapEntries hc]
          exact isAllPosCycleDecomp_swapEntries hc h1 h2)
        fun r hr ↦ hbds r (List.mem_cons_of_mem q hr)
  have hpair_bds : ∀ t < s, (1 ≤ (pairAt t).1 ∧ (pairAt t).1 ≤ n) ∧
      (1 ≤ (pairAt t).2 ∧ (pairAt t).2 ≤ n) := fun t ht ↦ by
    simpa [pairAt, entryAt_liftCycles] using And.intro
      (entryAt_natAbs_bds hop.isCycleDecomp
        (mk_mem_allPositions hj_cs (by omega : lj - 1 - t < lj)))
      (entryAt_natAbs_bds hop.isCycleDecomp (mk_mem_allPositions hk (by omega)))
  let Inv : ℕ → List (List ℕ) → Prop := fun t ct ↦
    IsCycleDecomp n (liftCycles ct) ∧ IsAllPosCycleDecomp (liftCycles ct) ∧
    (liftCycles ct).length = (liftCycles cs).length ∧
    (∀ i, ((liftCycles ct).getD i []).length = ((liftCycles cs).getD i []).length) ∧
    ∀ p ∈ allPositions (liftCycles cs),
      (∀ u < t, p ≠ (j, lj - 1 - u) ∧ p ≠ (k, r₀ - u)) → natEntryAt ct p = natEntryAt cs p
  have hstep_inv : ∀ t < s, ∀ ct, Inv t ct →
      natEntryAt ct (j, lj - 1 - t) = (pairAt t).1 ∧
      natEntryAt ct (k, r₀ - t) = (pairAt t).2 ∧
      Inv (t + 1) (elizaldeSwapEntries ct (pairAt t).1 (pairAt t).2) := by
    intro t ht ct ⟨hcd_t, hpos_t, hlen_t, hclen_t, hunsw_t⟩
    have hpx_m : (j, lj - 1 - t) ∈ allPositions (liftCycles cs) :=
      mk_mem_allPositions hj_cs (by omega)
    have hpy_m : (k, r₀ - t) ∈ allPositions (liftCycles cs) := mk_mem_allPositions hk (by omega)
    have hx_eq : natEntryAt ct (j, lj - 1 - t) = (pairAt t).1 := hunsw_t _ hpx_m fun u hu ↦
      ⟨fun h ↦ by have := (Prod.mk.inj h).2; omega, fun h ↦ by have := (Prod.mk.inj h).1; omega⟩
    have hy_eq' : natEntryAt ct (k, r₀ - t) = (pairAt t).2 := hunsw_t _ hpy_m fun u hu ↦
      ⟨fun h ↦ by have := (Prod.mk.inj h).1; omega, fun h ↦ by have := (Prod.mk.inj h).2; omega⟩
    obtain ⟨hb1, hb2⟩ := hpair_bds t ht
    have hall_t : allPositions (liftCycles ct) = allPositions (liftCycles cs) := by
      simp only [allPositions, hlen_t]; exact List.flatMap_congr fun i _ ↦ by rw [hclen_t i]
    have hlift1 := liftCycles_elizaldeSwapEntries hpos_t (pairAt t).1 (pairAt t).2
    refine ⟨hx_eq, hy_eq', hlift1 ▸ hcd_t.swapEntries hb1 hb2,
      hlift1 ▸ isAllPosCycleDecomp_swapEntries hpos_t hb1.1 hb2.1,
      by rw [hlift1, length_swapEntries, hlen_t], fun i ↦ by
        rw [hlift1, ← hclen_t i]
        simpa [swapEntries_def] using congrArg List.length
          (getD_map_eq (liftCycles ct) (List.map (swapAbsVal (pairAt t).1 (pairAt t).2)) i []),
      fun p hp hp_ne ↦ ?_⟩
    have hne_x : (entryAt (liftCycles ct) p).natAbs ≠ (pairAt t).1 := fun heq ↦
      (hp_ne t (Nat.lt_succ_self t)).1 (inj_pos_of_natAbs_eq' hcd_t (hall_t ▸ hp) (hall_t ▸ hpx_m)
        (by rw [entryAt_liftCycles (p := (j, lj - 1 - t)), hx_eq, Int.natAbs_natCast]; exact heq))
    have hne_y : (entryAt (liftCycles ct) p).natAbs ≠ (pairAt t).2 := fun heq ↦
      (hp_ne t (Nat.lt_succ_self t)).2 (inj_pos_of_natAbs_eq' hcd_t (hall_t ▸ hp) (hall_t ▸ hpy_m)
        (by rw [entryAt_liftCycles (p := (k, r₀ - t)), hy_eq', Int.natAbs_natCast]; exact heq))
    have hent := entryAt_swapEntries hb1.1 hb2.1 (liftCycles ct) p
    rw [← hlift1, swapAbsVal_def, ite_f hne_x, ite_f hne_y,
      entryAt_liftCycles, entryAt_liftCycles] at hent
    exact (Nat.cast_inj.mp hent).trans (hunsw_t p hp fun u hu ↦ hp_ne u (by omega))
  have hmain : ∀ rem t fuel ct, rem = s - 1 - t → t < s → s - t ≤ fuel → Inv t ct →
      elizaldeWhile2 j fuel ct (pairAt t).1 (pairAt t).2 =
        (((List.range s).drop t).map pairAt).foldl
          (fun acc q ↦ elizaldeSwapEntries acc q.1 q.2) ct := by
    intro rem; induction rem with
    | zero =>
      intro t fuel ct hrem ht hfuel hinv
      obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨hx_eq, hy_eq', hinv1⟩ := hstep_inv t ht ct hinv
      have hdrop : (List.range s).drop t = [t] := by
        rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_range]
        congr 1; exact List.drop_eq_nil_iff.mpr (by simp; omega)
      rw [hdrop, List.map_singleton, List.foldl_cons, List.foldl_nil]; dsimp only [elizaldeWhile2]
      by_cases hfirst : (pairAt t).1 = natCycleHead ct j ∨ (pairAt t).2 = natCycleHead ct j
      · exact ite_t hfirst
      · rw [ite_f hfirst]
        have hall_t : allPositions (liftCycles ct) = allPositions (liftCycles cs) := by
          simp only [allPositions, hinv.2.2.1]
          exact List.flatMap_congr fun i _ ↦ by rw [hinv.2.2.2.1 i]
        have hfind_x : natFindPos? ct (pairAt t).1 = some (j, lj - 1 - t) := by
          rw [← findPos?_liftCycles, ← hx_eq]; simpa [entryAt_liftCycles] using
            findPos?_entryAt_of_mem hinv.1
              (hall_t ▸ mk_mem_allPositions hj_cs (by omega : lj - 1 - t < lj))
        have hfind_y : natFindPos? ct (pairAt t).2 = some (k, r₀ - t) := by
          rw [← findPos?_liftCycles, ← hy_eq']; simpa [entryAt_liftCycles] using
            findPos?_entryAt_of_mem hinv.1 (hall_t ▸ mk_mem_allPositions hk (by omega))
        rw [hfind_x, hfind_y]; dsimp only
        have hrj_pos : 0 < lj - 1 - t := by
          by_contra h0; apply hfirst; left; rw [← hx_eq, show lj - 1 - t = 0 by omega]; rfl
        have hgap := ((hterm t ht).2.2.mp (by omega)).resolve_left (by omega)
        have hpx_prev : natPrevAtPos (elizaldeSwapEntries ct (pairAt t).1 (pairAt t).2)
            (j, lj - 1 - t) = natPrevAtPos cs (j, lj - 1 - t) := by
          simp only [natPrevAtPos, ite_f (Nat.ne_of_gt hrj_pos)]
          exact hinv1.2.2.2.2 (j, lj - 1 - t - 1) (mk_mem_allPositions hj_cs (by omega))
            fun u hu ↦ ⟨fun h ↦ by have := (Prod.mk.inj h).2; omega,
              fun h ↦ by have := (Prod.mk.inj h).1; omega⟩
        have hpy_prev : natPrevAtPos (elizaldeSwapEntries ct (pairAt t).1 (pairAt t).2)
            (k, r₀ - t) = natPrevAtPos cs (k, r₀ - t) := by
          have hlk_eq : (cs.getD k []).length = ((liftCycles cs).getD k []).length := by
            rw [getD_liftCycles, List.length_map]
          have hcl1 : ((elizaldeSwapEntries ct (pairAt t).1 (pairAt t).2).getD k []).length =
              (cs.getD k []).length := by
            rw [← List.length_map (f := (Nat.cast : ℕ → ℤ)), ← getD_liftCycles, hinv1.2.2.2.1 k,
              ← hlk_eq]
          simp only [natPrevAtPos, hcl1]; split_ifs
          · exact hinv1.2.2.2.2 (k, (cs.getD k []).length - 1) (mk_mem_allPositions hk (by omega))
              fun u hu ↦ ⟨fun h ↦ by have := (Prod.mk.inj h).1; omega,
                fun h ↦ by have := (Prod.mk.inj h).2; omega⟩
          · exact hinv1.2.2.2.2 (k, r₀ - t - 1) (mk_mem_allPositions hk (by omega))
              fun u hu ↦ ⟨fun h ↦ by have := (Prod.mk.inj h).1; omega,
                fun h ↦ by have := (Prod.mk.inj h).2; omega⟩
        rw [hpx_prev, hpy_prev]; rw [prevAtPos_liftCycles, prevAtPos_liftCycles, lt_abs] at hgap
        exact ite_f (by omega)
    | succ rem' ih =>
      intro t fuel ct hrem ht hfuel hinv
      have ht1 : t + 1 < s := by omega
      obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
      obtain ⟨hx_eq, hy_eq', hinv1⟩ := hstep_inv t ht ct hinv
      have hnot_stop : ¬ ((j, lj - 1 - t).2 = 0 ∨
          1 < |prevAtPos (liftCycles cs) (j, lj - 1 - t) -
            prevAtPos (liftCycles cs) (k, r₀ - t)|) :=
        fun h ↦ Nat.ne_of_lt ht1 ((hterm t ht).2.2.mpr h)
      push Not at hnot_stop
      have hrj_pos : 0 < lj - 1 - t := by dsimp at hnot_stop; omega
      have hrk_pos : 0 < r₀ - t := by omega
      have hall_t : allPositions (liftCycles ct) = allPositions (liftCycles cs) := by
        simp only [allPositions, hinv.2.2.1]
        exact List.flatMap_congr fun i _ ↦ by rw [hinv.2.2.2.1 i]
      have hnot_first :
          ¬ ((pairAt t).1 = natCycleHead ct j ∨ (pairAt t).2 = natCycleHead ct j) := by
        have hhd_m : (j, 0) ∈ allPositions (liftCycles ct) :=
          hall_t ▸ mk_mem_allPositions hj_cs (by omega)
        rintro (h1 | h2)
        · have := (Prod.mk.inj (inj_pos_of_natAbs_eq' hinv.1
            (hall_t ▸ mk_mem_allPositions hj_cs (by omega : lj - 1 - t < lj)) hhd_m
            (by rw [entryAt_liftCycles, entryAt_liftCycles, hx_eq]; exact h1))).2; omega
        · have := (Prod.mk.inj (inj_pos_of_natAbs_eq' hinv.1
            (hall_t ▸ mk_mem_allPositions hk (by omega)) hhd_m
            (by rw [entryAt_liftCycles, entryAt_liftCycles, hy_eq']; exact h2))).1; omega
      have hfind_x : natFindPos? ct (pairAt t).1 = some (j, lj - 1 - t) := by
        rw [← findPos?_liftCycles, ← hx_eq]; simpa [entryAt_liftCycles] using
          findPos?_entryAt_of_mem hinv.1
            (hall_t ▸ mk_mem_allPositions hj_cs (by omega : lj - 1 - t < lj))
      have hfind_y : natFindPos? ct (pairAt t).2 = some (k, r₀ - t) := by
        rw [← findPos?_liftCycles, ← hy_eq']; simpa [entryAt_liftCycles] using
          findPos?_entryAt_of_mem hinv.1 (hall_t ▸ mk_mem_allPositions hk (by omega))
      have hpx_prev : natPrevAtPos (elizaldeSwapEntries ct (pairAt t).1 (pairAt t).2)
          (j, lj - 1 - t) = (pairAt (t + 1)).1 := by
        simp only [natPrevAtPos, ite_f (Nat.ne_of_gt hrj_pos),
          show lj - 1 - t - 1 = lj - 1 - (t + 1) by omega]
        exact hinv1.2.2.2.2 (j, lj - 1 - (t + 1)) (mk_mem_allPositions hj_cs (by omega))
          fun u hu ↦ ⟨fun h ↦ by have := (Prod.mk.inj h).2; omega,
            fun h ↦ by have := (Prod.mk.inj h).1; omega⟩
      have hpy_prev : natPrevAtPos (elizaldeSwapEntries ct (pairAt t).1 (pairAt t).2)
          (k, r₀ - t) = (pairAt (t + 1)).2 := by
        simp only [natPrevAtPos, ite_f (Nat.ne_of_gt hrk_pos),
          show r₀ - t - 1 = r₀ - (t + 1) by omega]
        exact hinv1.2.2.2.2 (k, r₀ - (t + 1)) (mk_mem_allPositions hk (by omega))
          fun u hu ↦ ⟨fun h ↦ by have := (Prod.mk.inj h).1; omega,
            fun h ↦ by have := (Prod.mk.inj h).2; omega⟩
      have hne_next : (pairAt (t + 1)).1 ≠ (pairAt (t + 1)).2 := fun heq ↦ by
        have := (Prod.mk.inj (inj_pos_of_natAbs_eq' hop.isCycleDecomp
          (mk_mem_allPositions hj_cs (by omega : lj - 1 - (t + 1) < lj))
          (mk_mem_allPositions hk (r := r₀ - (t + 1)) (by omega))
          (by rw [entryAt_liftCycles, entryAt_liftCycles]; exact heq))).1; omega
      have hdiff_next : (pairAt (t + 1)).1 + 1 = (pairAt (t + 1)).2 ∨
          (pairAt (t + 1)).2 + 1 = (pairAt (t + 1)).1 := by
        have hle := hnot_stop.2
        rw [prevAtPos_liftCycles, prevAtPos_liftCycles] at hle
        have h1 : natPrevAtPos cs (j, lj - 1 - t) = (pairAt (t + 1)).1 := by
          simp only [natPrevAtPos, ite_f (Nat.ne_of_gt hrj_pos)]
          change natEntryAt cs (j, lj - 1 - t - 1) = natEntryAt cs (j, lj - 1 - (t + 1))
          exact congrArg (natEntryAt cs) (Prod.ext rfl (by omega))
        have h2 : natPrevAtPos cs (k, r₀ - t) = (pairAt (t + 1)).2 := by
          simp only [natPrevAtPos, ite_f (Nat.ne_of_gt hrk_pos)]
          change natEntryAt cs (k, r₀ - t - 1) = natEntryAt cs (k, r₀ - (t + 1))
          exact congrArg (natEntryAt cs) (Prod.ext rfl (by omega))
        rw [h1, h2, abs_le] at hle; omega
      have hdrop : (List.range s).drop t = t :: (List.range s).drop (t + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega), List.getElem_range]
      rw [hdrop, List.map_cons, List.foldl_cons]; dsimp only [elizaldeWhile2]
      rw [ite_f hnot_first, hfind_x, hfind_y]; dsimp only
      rw [hpx_prev, hpy_prev, ite_t hdiff_next]
      exact ih (t + 1) f' _ (by omega) ht1 (by omega) hinv1
  have h0_eq : (pairAt 0).1 = z ∧ (pairAt 0).2 = y :=
    ⟨by dsimp only [pairAt, natEntryAt, natCycleLast, lj, z]
        rw [getD_liftCycles, List.length_map, Nat.sub_zero],
     by rw [← hy_eq, ← hay, entryAt_liftCycles, Int.natAbs_natCast]; simp [pairAt]⟩
  have hrun := hmain (s - 1) 0 n cs (by omega) hs1 (by omega)
    ⟨hop.isCycleDecomp, hpos, rfl, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  rw [h0_eq.1, h0_eq.2, List.drop_zero] at hrun
  rw [hrun, hfold_lift _ cs hpos fun q hq ↦ by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact ⟨(hpair_bds t (List.mem_range.mp ht)).1.1, (hpair_bds t (List.mem_range.mp ht)).2.1⟩,
    ← hpairs_eq, ← hres_fold]; rfl

private lemma mem_alg1IterStates_step {n k : ℕ} {π : SignedPerm (n + 1)}
    (hπ : π ∈ cyclicSignedPermsPos n) (hk : k < (alg1InitCycles n π).length)
    {c : List (List ℤ)} (hc : c ∈ alg1IterStates n π k (alg1StartOfFor n π k))
    (hsp : swapPred n π (cycleDecompToSignedPerm n c) (cycleLast c k).natAbs
      (cycleLast c k + alg1ChooseEps n π (alg1StartOfFor n π k)
        (cycleLast (alg1StartOfFor n π k) k)).natAbs = true) :
    c ∈ (alg1IterStates n π k (alg1StartOfFor n π k)).dropLast ∧
    alg1While2 n π k n c (cycleLast c k).natAbs
      (cycleLast c k + alg1ChooseEps n π (alg1StartOfFor n π k)
        (cycleLast (alg1StartOfFor n π k) k)).natAbs ∈
      alg1IterStates n π k (alg1StartOfFor n π k) := by
  set cs₀ := alg1StartOfFor n π k; set ε := alg1ChooseEps n π cs₀ (cycleLast cs₀ k)
  obtain ⟨_, hop₀, hunc₀, hfb₀⟩ := alg1StartOfFor_invariant hπ (Nat.le_of_lt hk)
  have hterm := alg1While1_terminates hπ (hop₀.length_eq ▸ hk) hop₀ hunc₀ hfb₀
  dsimp only [alg1IterStates] at hc ⊢; split_ifs at hc ⊢ with hor
  · rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _), List.dropLast_singleton,
      List.append_nil]
    have hmem_steps : c ∈ (alg1While1Steps n π k ε n cs₀).map Prod.fst :=
      (List.mem_append.mp hc).elim id fun h2 ↦
        absurd (hterm.2.1 ▸ (List.mem_singleton.mp h2 ▸ hsp)) Bool.false_ne_true
    refine ⟨hmem_steps, ?_⟩
    have haux : ∀ (fuel : ℕ) (d : List (List ℤ)),
        c ∈ (alg1While1Steps n π k ε fuel d).map Prod.fst →
        alg1While2 n π k n c (cycleLast c k).natAbs (cycleLast c k + ε).natAbs ∈
          (alg1While1Steps n π k ε fuel d).map Prod.fst ++ [alg1While1 n π k ε fuel d] := by
      intro fuel; induction fuel with
      | zero => intro d hd; simp [alg1While1Steps] at hd
      | succ f ih =>
        intro d hd; rw [alg1While1Steps] at hd ⊢; rw [alg1While1]; dsimp only at hd ⊢
        split_ifs at hd ⊢
        · rw [List.map_cons] at hd ⊢
          rcases List.mem_cons.mp hd with rfl | htl
          · refine List.mem_cons_of_mem c ?_
            set c1 := alg1While2 n π k n c (cycleLast c k).natAbs (cycleLast c k + ε).natAbs
            change c1 ∈ (alg1While1Steps n π k ε f c1).map Prod.fst ++ [alg1While1 n π k ε f c1]
            cases f with
            | zero => simp [alg1While1Steps, alg1While1]
            | succ f' => rw [alg1While1Steps, alg1While1]; dsimp only; split_ifs <;> simp
          · exact List.mem_cons_of_mem d (ih _ htl)
        · simp at hd
    exact haux n cs₀ hmem_steps
  · exfalso; rw [List.mem_singleton.mp hc] at hsp
    obtain ⟨hpm, hpp⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hor)
    have hε_cases : ε = -1 ∨ ε = 1 := by dsimp only [ε, alg1ChooseEps]; split_ifs <;> simp
    rcases hε_cases with h | h <;> rw [h] at hsp
    · rw [show cycleLast cs₀ k + (-1 : ℤ) = cycleLast cs₀ k - 1 by omega] at hsp
      exact Bool.false_ne_true (hpm ▸ hsp)
    · exact Bool.false_ne_true (hpp ▸ hsp)

private lemma liftCycles_elizaldeWhile1 {n j : ℕ} {ω : Equiv.Perm (Fin (n + 1))}
    (hω : ω ∈ cyclicPerms (n + 1))
    (hj : j < (alg1InitCycles n (SignedPerm.permEmbedHom (n + 1) ω)).length)
    {inc : Bool}
    (hinc : (if inc then (1 : ℤ) else -1) =
      alg1ChooseEps n (SignedPerm.permEmbedHom (n + 1) ω)
        (alg1StartOfFor n (SignedPerm.permEmbedHom (n + 1) ω) j)
        (cycleLast (alg1StartOfFor n (SignedPerm.permEmbedHom (n + 1) ω) j) j)) :
    ∀ (fuel : ℕ) (cs : List (List ℕ)),
      liftCycles cs ∈ alg1IterStates n (SignedPerm.permEmbedHom (n + 1) ω) j
        (alg1StartOfFor n (SignedPerm.permEmbedHom (n + 1) ω) j) →
      liftCycles (elizaldeWhile1 n ω j inc fuel cs) =
        alg1While1 n (SignedPerm.permEmbedHom (n + 1) ω) j
          (if inc then (1 : ℤ) else -1) fuel (liftCycles cs) := by
  intro fuel; induction fuel with
  | zero => intro _ _; rfl
  | succ f ih =>
    intro cs hcs
    rw [elizaldeWhile1, alg1While1]; dsimp only
    rw [elizaldeCond_eq_swapPred hω hj hcs inc]
    by_cases hsp : swapPred n (SignedPerm.permEmbedHom (n + 1) ω)
        (cycleDecompToSignedPerm n (liftCycles cs)) (cycleLast (liftCycles cs) j).natAbs
        (cycleLast (liftCycles cs) j + if inc then (1 : ℤ) else -1).natAbs = true
    · rw [ite_t hsp, ite_t hsp]
      have hstep := mem_alg1IterStates_step (permEmbedHom_mem_cyclicSignedPermsPos hω) hj hcs
        (hinc ▸ hsp)
      have hw2 := liftCycles_elizaldeWhile2 hω hj hstep.1 hinc
      dsimp only at hw2
      rw [ih _ (hw2.symm ▸ (hinc ▸ hstep.2)), hw2]
    · rw [ite_f hsp, ite_f hsp]

private lemma liftCycles_elizaldeForStep {n j : ℕ} {ω : Equiv.Perm (Fin (n + 1))}
    (hω : ω ∈ cyclicPerms (n + 1))
    (hj : j < (alg1InitCycles n (SignedPerm.permEmbedHom (n + 1) ω)).length)
    {cs : List (List ℕ)}
    (hcs : liftCycles cs = alg1StartOfFor n (SignedPerm.permEmbedHom (n + 1) ω) j) :
    liftCycles (elizaldeForStep n ω j cs) =
      alg1ForStep n (SignedPerm.permEmbedHom (n + 1) ω) j (liftCycles cs) := by
  set π := SignedPerm.permEmbedHom (n + 1) ω
  have hmem : liftCycles cs ∈ alg1IterStates n π j (alg1StartOfFor n π j) := by
    have h := List.head_mem (alg1IterStates_ne_nil n π j (alg1StartOfFor n π j))
    rw [head_alg1IterStates] at h; rwa [hcs]
  have hpm := elizaldeCond_eq_swapPred hω hj hmem false
  have hpp := elizaldeCond_eq_swapPred hω hj hmem true
  simp only [Bool.false_eq_true, ↓reduceIte] at hpm hpp
  have hsub : cycleLast (liftCycles cs) j + (-1 : ℤ) = cycleLast (liftCycles cs) j - 1 := by omega
  rw [hsub] at hpm
  dsimp only [elizaldeForStep, alg1ForStep]; rw [hpm, hpp]
  split_ifs with hor
  · have hinc : (if elizaldeChooseDir n ω cs (natCycleLast cs j) then (1 : ℤ) else -1) =
        alg1ChooseEps n π (alg1StartOfFor n π j) (cycleLast (alg1StartOfFor n π j) j) := by
      rw [← hcs]
      simp only [elizaldeChooseDir, alg1ChooseEps, hpm, hpp]
      by_cases hboth : (swapPred n π (cycleDecompToSignedPerm n (liftCycles cs))
          (cycleLast (liftCycles cs) j).natAbs (cycleLast (liftCycles cs) j - 1).natAbs &&
          swapPred n π (cycleDecompToSignedPerm n (liftCycles cs))
          (cycleLast (liftCycles cs) j).natAbs (cycleLast (liftCycles cs) j + 1).natAbs) = true
      · rw [ite_t hboth, ite_t hboth]
        have hb_m := ((obs_reduction2 hω hj hmem (Or.inl rfl)).mp
          (hsub.symm ▸ (Bool.and_eq_true_iff.mp hboth).1)).1
        have hb_p := ((obs_reduction2 hω hj hmem (Or.inr rfl)).mp
          (Bool.and_eq_true_iff.mp hboth).2).1
        rw [cycleLast_liftCycles] at hb_m hb_p ⊢
        rw [evalSigned_permEmbedHom_eq_evalUnsigned, evalSigned_permEmbedHom_eq_evalUnsigned,
          show ((natCycleLast cs j : ℤ) - 1).natAbs = natCycleLast cs j - 1 by omega,
          show ((natCycleLast cs j : ℤ) + 1).natAbs = natCycleLast cs j + 1 by omega]
        by_cases hlt : evalUnsigned ω (natCycleLast cs j - 1) <
            evalUnsigned ω (natCycleLast cs j + 1)
        · rw [ite_t (decide_eq_true hlt), ite_t (Int.ofNat_lt.mpr hlt)]
        · rw [ite_f (by simp [hlt]), ite_f (by omega)]
      · rw [ite_f hboth, ite_f hboth]
    rw [liftCycles_elizaldeWhile1 hω hj hinc n cs hmem, hinc, hcs]
  · rfl

/-- Algorithm 3 agrees with the restriction of $\Phi$ to $\mathfrak{C}_{S, n + 1}$
(`main.tex:1173-1204`). -/
theorem permEmbedHom_elizaldePhi_eq_Phi {n : ℕ} {ω : Equiv.Perm (Fin (n + 1))}
    (hω : ω ∈ cyclicPerms (n + 1)) :
    SignedPerm.permEmbedHom n (elizaldePhi n ω) =
      Phi n (SignedPerm.permEmbedHom (n + 1) ω) := by
  set π := SignedPerm.permEmbedHom (n + 1) ω
  have hπ := permEmbedHom_mem_cyclicSignedPermsPos hω
  have hfold : ∀ k ≤ (alg1InitCycles n π).length,
      liftCycles ((List.range k).foldl (fun cs j ↦ elizaldeForStep n ω j cs)
        (elizaldeInitCycles n ω)) = alg1StartOfFor n π k := fun k ↦ by
    induction k with
    | zero => intro _; exact liftCycles_elizaldeInitCycles n ω
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        show alg1StartOfFor n π (k + 1) = alg1ForStep n π k (alg1StartOfFor n π k) by
          simp [alg1StartOfFor, List.range_succ, List.foldl_append]]
      have hih := ih (Nat.le_of_succ_le hk)
      rw [liftCycles_elizaldeForStep hω hk hih, hih]
  have hcyc : liftCycles (elizaldeCycles n ω) = alg1Cycles n π := by
    rw [elizaldeCycles_def]; dsimp only
    have hlen : (elizaldeInitCycles n ω).length = (alg1InitCycles n π).length := by
      simpa [liftCycles] using congrArg List.length (liftCycles_elizaldeInitCycles n ω)
    rw [hlen]; exact hfold _ le_rfl
  rw [elizaldePhi_def,
    permEmbedHom_elizaldeCycleToPerm (hcyc.symm ▸ (isCanonicalCycleDecomp_alg1Cycles hπ).1),
    hcyc, ← phi, (obs_reduction1 hω).2.2.1]

/-- Algorithm 3 agrees with the underlying permutation of $\phi$ on $\mathfrak{C}_{S, n + 1}$
(`main.tex:1173-1204`). -/
theorem elizaldePhi_eq_phi_perm {n : ℕ} {ω : Equiv.Perm (Fin (n + 1))}
    (hω : ω ∈ cyclicPerms (n + 1)) :
    elizaldePhi n ω = (phi n (SignedPerm.permEmbedHom (n + 1) ω)).perm := by
  have h := congrArg SignedPerm.perm (permEmbedHom_elizaldePhi_eq_Phi hω)
  rwa [SignedPerm.permEmbedHom_perm, (obs_reduction1 hω).2.2.1] at h

end LiftingAlgorithm3

section TheoremElizalde

/-- Inverse of Elizalde's bijection $\psi|_{S_n} : S_n \to \mathfrak{C}_{S, n + 1}$, obtained by
restricting Algorithm 2 to unsigned permutations. -/
def elizaldePsi (n : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (psi n (SignedPerm.permEmbedHom n σ)).perm

lemma elizaldePsi_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    elizaldePsi n σ = (psi n (SignedPerm.permEmbedHom n σ)).perm := by rfl

/-- `elizaldePsi n` maps every permutation in $S_n$ into $\mathfrak{C}_{S, n + 1}$. -/
theorem elizaldePsi_mem_cyclicPerms (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    elizaldePsi n σ ∈ cyclicPerms (n + 1) := by
  rw [mem_cyclicPerms_iff, elizaldePsi_def]
  exact (isCyclicSignedPerm_iff _).mp
    ((mem_cyclicSignedPermsPos_iff _).mp (psi_mem_cyclicSignedPermsPos n _)).1

/-- Left inverse identity `elizaldePsi n (elizaldePhi n ω) = ω` on $\mathfrak{C}_{S, n + 1}$. -/
theorem elizaldePsi_elizaldePhi_eq {n : ℕ} {ω : Equiv.Perm (Fin (n + 1))}
    (hω : ω ∈ cyclicPerms (n + 1)) :
    elizaldePsi n (elizaldePhi n ω) = ω := by
  rw [elizaldePsi_def, permEmbedHom_elizaldePhi_eq_Phi hω, (obs_reduction1 hω).2.2.1,
    psi_phi_eq (permEmbedHom_mem_cyclicSignedPermsPos hω), SignedPerm.permEmbedHom_perm]

/-- Right inverse identity `elizaldePhi n (elizaldePsi n σ) = σ` on $S_n$. -/
theorem elizaldePhi_elizaldePsi_eq (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    elizaldePhi n (elizaldePsi n σ) = σ := by
  have hembed : SignedPerm.permEmbedHom (n + 1) (elizaldePsi n σ) =
      psi n (SignedPerm.permEmbedHom n σ) :=
    (eq_permEmbedHom_of_negStat_eq_zero
      ((negStat_psi_eq n _).trans (negStat_permEmbedHom_eq_zero σ))).symm
  have hcyc := elizaldePsi_mem_cyclicPerms n σ
  apply SignedPerm.permEmbedHom_injective n
  rw [permEmbedHom_elizaldePhi_eq_Phi hcyc, (obs_reduction1 hcyc).2.2.1, hembed, phi_psi_eq]

/-- Explicit bijection $\mathfrak{C}_{S, n + 1} \simeq S_n$ constructed by Algorithm 3 and its
inverse `elizaldePsi`. -/
def elizaldeEquiv (n : ℕ) :
    {ω : Equiv.Perm (Fin (n + 1)) // ω ∈ cyclicPerms (n + 1)} ≃ Equiv.Perm (Fin n) where
  toFun ω := elizaldePhi n ω.1
  invFun σ := ⟨elizaldePsi n σ, elizaldePsi_mem_cyclicPerms n σ⟩
  left_inv ω := Subtype.ext (elizaldePsi_elizaldePhi_eq ω.2)
  right_inv σ := elizaldePhi_elizaldePsi_eq n σ

/-- Theorem 1.1 (`\label{thm:elizalde}`, `main.tex:79-83`): for every positive integer $n$,
`elizaldePhi n` is a bijection from $\mathfrak{C}_{S, n + 1}$ to $S_n$ preserving all descents
in $\{1, \dots, n - 1\}$ (expressed both on canonical 0-indexed `Equiv.Perm.descentSet` and in the
1-indexed `Finset ℕ` convention of `main.tex:81`). -/
theorem thm_elizalde {n : ℕ} (hn : 1 ≤ n) :
    Set.BijOn (elizaldePhi n) (cyclicPerms (n + 1) : Set (Equiv.Perm (Fin (n + 1)))) Set.univ ∧
    (∀ ω ∈ cyclicPerms (n + 1), ∀ i : Fin n, i.val + 1 < n →
      (i.castSucc ∈ ω.descentSet ↔ i ∈ (elizaldePhi n ω).descentSet)) ∧
    (∀ ω ∈ cyclicPerms (n + 1),
      (ω.descentSet.map
          ⟨fun k : Fin (n + 1) ↦ k.val + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩) ∩
        Finset.Icc 1 (n - 1) =
      (elizaldePhi n ω).descentSet.map
        ⟨fun k : Fin n ↦ k.val + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩) := by
  have hbij : Set.BijOn (elizaldePhi n)
      (cyclicPerms (n + 1) : Set (Equiv.Perm (Fin (n + 1)))) Set.univ := by
    refine ⟨fun _ _ ↦ trivial, fun a ha b hb hab ↦ ?_, fun σ _ ↦
      ⟨elizaldePsi n σ, elizaldePsi_mem_cyclicPerms n σ, elizaldePhi_elizaldePsi_eq n σ⟩⟩
    have := congrArg (elizaldePsi n) hab
    rwa [elizaldePsi_elizaldePhi_eq ha, elizaldePsi_elizaldePhi_eq hb] at this
  have hdes_pt : ∀ ω ∈ cyclicPerms (n + 1), ∀ i : Fin n, i.val + 1 < n →
      (i.castSucc ∈ ω.descentSet ↔ i ∈ (elizaldePhi n ω).descentSet) := by
    intro ω hω i hi
    have hicc := Finset.ext_iff.mp
      (descentSet_phi_inter_Icc (permEmbedHom_mem_cyclicSignedPermsPos hω)) (i.val + 1)
    have hmem_icc : i.val + 1 ∈ Finset.Icc 1 (n - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, Nat.le_sub_one_of_lt hi⟩
    simp only [Finset.mem_inter, hmem_icc, and_true] at hicc
    rw [← (obs_reduction1 hω).2.2.1, ← permEmbedHom_elizaldePhi_eq_Phi hω,
      mem_descentSet_permEmbedHom_iff, mem_descentSet_permEmbedHom_iff] at hicc
    have hb1 : 1 ≤ i.val + 1 ∧ i.val + 1 < n + 1 := ⟨by omega, by omega⟩
    have hb2 : 1 ≤ i.val + 1 ∧ i.val + 1 < n := ⟨by omega, hi⟩
    have hcast : (⟨i.val + 1 - 1, by omega⟩ : Fin (n + 1)) = i.castSucc := Fin.ext (by simp)
    have hfin : (⟨i.val + 1 - 1, by omega⟩ : Fin n) = i := Fin.ext (by simp)
    exact ⟨fun h ↦ by
      obtain ⟨_, h'⟩ := hicc.mp ⟨hb1, hcast.symm ▸ h⟩
      exact hfin ▸ h',
      fun h ↦ by
      obtain ⟨_, h'⟩ := hicc.mpr ⟨hb2, hfin.symm ▸ h⟩
      exact hcast ▸ h'⟩
  refine ⟨hbij, hdes_pt, fun ω hω ↦ ?_⟩
  ext d
  simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨k, hk, rfl⟩, _, hle⟩
    have hk_lt : k.val + 1 < n := (Nat.lt_iff_le_pred hn).mpr hle
    have hcast : (⟨k.val, by omega⟩ : Fin n).castSucc = k := Fin.ext rfl
    exact ⟨⟨k.val, by omega⟩, (hdes_pt ω hω ⟨k.val, by omega⟩ hk_lt).mp (by rwa [hcast]), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    have hk_lt : k.val + 1 < n :=
      ((Equiv.Perm.isDescentAt_iff (elizaldePhi n ω) k).mp
        ((Equiv.Perm.mem_descentSet_iff (elizaldePhi n ω) k).mp hk)).1
    exact ⟨⟨k.castSucc, (hdes_pt ω hω k hk_lt).mpr hk, rfl⟩,
      ⟨Nat.succ_le_succ (Nat.zero_le k.val), (Nat.lt_iff_le_pred hn).mp hk_lt⟩⟩

/-- Existential phrasing of Theorem 1.1 (`\label{thm:elizalde}`, `main.tex:79-83`). -/
theorem thm_elizalde_exists {n : ℕ} (hn : 1 ≤ n) :
    ∃ φ : Equiv.Perm (Fin (n + 1)) → Equiv.Perm (Fin n),
      Set.BijOn φ (cyclicPerms (n + 1) : Set (Equiv.Perm (Fin (n + 1)))) Set.univ ∧
      (∀ ω ∈ cyclicPerms (n + 1), ∀ i : Fin n, i.val + 1 < n →
        (i.castSucc ∈ ω.descentSet ↔ i ∈ (φ ω).descentSet)) ∧
      (∀ ω ∈ cyclicPerms (n + 1),
        (ω.descentSet.map
            ⟨fun k : Fin (n + 1) ↦ k.val + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩) ∩
          Finset.Icc 1 (n - 1) =
        (φ ω).descentSet.map
          ⟨fun k : Fin n ↦ k.val + 1, fun _ _ h ↦ Fin.ext (Nat.succ.inj h)⟩) :=
  ⟨elizaldePhi n, thm_elizalde hn⟩

end TheoremElizalde

end Papers.arxiv_2508_02432
