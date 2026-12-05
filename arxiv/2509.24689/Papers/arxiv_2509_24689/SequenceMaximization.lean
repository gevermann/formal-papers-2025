module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assalé Adjé, "$\mathcal{KL}$ and Lyapunov
   Approaches for Discrete-time Peak Computation Problems", arXiv:2509.24689,
   https://arxiv.org/abs/2509.24689. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24689.Defs

/-!
# Sequence Maximization Foundations and DPCP Reduction (`arXiv:2509.24689`)

Formalization of Section 2.1 (discrete-time peak computation problem shift invariance, reduction to
sequence maximization, bounded/upper-semicontinuous finiteness, and stopping integer properties)
and Sections 3.1.1–3.1.2 (Propositions 1–5, Theorem 1, Corollary 1) from Assalé Adjé,
*"$\mathcal{KL}$ and Lyapunov Approaches for Discrete-time Peak Computation Problems"*
(`arXiv:2509.24689`), under standard Lean axioms. Section 3.1.3 (Propositions 6–8, Theorems 2–3,
and Algorithm 1) is formalized in `Papers.arxiv-2509.24689.SequenceMaximizationAlgo`.

## Source correspondence

- Section 2.1: shift invariance, `dpcpDirectValEReal`–`seqSupEReal` equality, bounded/USC
  sufficient condition for `HoldsMainAssum`, stopping integer properties.
- Section 3.1.1: Proposition 1, rank remark,
  Proposition 2.
- Section 3.1.2: `omegaUnitSet` and `omegaInv` API, Proposition 3,
  Proposition 4, usefulness remark,
  Theorem 1, Corollary 1,
  Proposition 5.
-/

public section

open Filter Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2509_24689

/-! ## 1. Discrete-Time Peak Computation Problem Reduction (Section 2.1) -/

private lemma coe_sSup_eq_sSup_coe {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) :
    ((sSup S : ℝ) : EReal) = sSup (((↑) : ℝ → EReal) '' S) := by
  apply le_antisymm
  · obtain ⟨r, hr⟩ := hbdd
    have hle : sSup (((↑) : ℝ → EReal) '' S) ≤ (r : EReal) :=
      sSup_le fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ EReal.coe_le_coe_iff.mpr (hr hx)
    have hbot : sSup (((↑) : ℝ → EReal) '' S) ≠ ⊥ := by
      obtain ⟨x₀, hx₀⟩ := hne
      have hx0_le : (x₀ : EReal) ≤ sSup (((↑) : ℝ → EReal) '' S) := le_sSup ⟨x₀, hx₀, rfl⟩
      intro hbot'
      rw [hbot'] at hx0_le
      exact (EReal.bot_lt_coe x₀).not_ge hx0_le
    have htop : sSup (((↑) : ℝ → EReal) '' S) ≠ ⊤ := (lt_of_le_of_lt hle (EReal.coe_lt_top r)).ne
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff]
    refine csSup_le hne fun x hx ↦ ?_
    rw [← EReal.coe_le_coe_iff, EReal.coe_toReal htop hbot]
    exact le_sSup ⟨x, hx, rfl⟩
  · exact sSup_le fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ EReal.coe_le_coe_iff.mpr (le_csSup hbdd hx)

private lemma add_coe_le_add_coe_iff (a b : EReal) (c : ℝ) :
    a + (c : EReal) ≤ b + (c : EReal) ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ add_le_add h le_rfl⟩
  cases a using EReal.rec with
  | bot => exact bot_le
  | top =>
    rw [EReal.top_add_coe] at h
    cases b using EReal.rec with
    | bot => simp at h
    | coe r => simp at h
    | top => exact le_rfl
  | coe r =>
    cases b using EReal.rec with
    | bot => simp [← EReal.coe_add] at h
    | coe s =>
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    | top => exact le_top

private lemma add_coe_right_injective (c : ℝ) :
    Function.Injective (fun x : EReal ↦ x + (c : EReal)) := fun a b h ↦
  le_antisymm ((add_coe_le_add_coe_iff a b c).mp h.le)
    ((add_coe_le_add_coe_iff b a c).mp h.symm.le)

private lemma iSup_add_coe {ι : Type*} (f : ι → EReal) (c : ℝ) :
    (⨆ i, f i + (c : EReal)) = (⨆ i, f i) + (c : EReal) := by
  apply le_antisymm (iSup_le fun i ↦ add_le_add (le_iSup f i) le_rfl)
  have hle_of : ∀ r : ℝ, (⨆ i, f i + (c : EReal)) ≤ (r : EReal) →
      (⨆ i, f i) ≤ ((r - c : ℝ) : EReal) := by
    intro r hr
    refine iSup_le fun i ↦ (add_coe_le_add_coe_iff (f i) ((r - c : ℝ) : EReal) c).mp ?_
    have hi := le_trans (le_iSup (fun j ↦ f j + (c : EReal)) i) hr
    rwa [← EReal.coe_add, sub_add_cancel]
  cases hsup : (⨆ i, f i) using EReal.rec with
  | bot => simp
  | top =>
    rw [EReal.top_add_coe]
    by_contra hlt
    rw [not_le] at hlt
    cases hs : (⨆ i, f i + (c : EReal)) using EReal.rec with
    | top => exact absurd hs hlt.ne
    | bot =>
      exact absurd (hle_of 0 (hs ▸ bot_le)) (by rw [hsup]; exact (EReal.coe_lt_top _).not_ge)
    | coe r =>
      exact absurd (hle_of r (hs ▸ le_rfl)) (by rw [hsup]; exact (EReal.coe_lt_top _).not_ge)
  | coe r =>
    rw [← EReal.coe_add]
    by_contra hlt
    rw [not_le] at hlt
    cases hs : (⨆ i, f i + (c : EReal)) using EReal.rec with
    | top => exact not_top_lt (hs ▸ hlt)
    | bot =>
      have hbot : ∀ i, f i = ⊥ := fun i ↦ by
        have hi : f i + (c : EReal) ≤ ⊥ := hs ▸ le_iSup (fun j ↦ f j + (c : EReal)) i
        rw [le_bot_iff, EReal.add_eq_bot_iff] at hi
        exact hi.resolve_right (EReal.coe_ne_bot c)
      have htop_eq : (⨆ i, f i) = ⊥ := by simp [hbot]
      rw [hsup] at htop_eq
      exact (EReal.bot_lt_coe r).ne htop_eq.symm
    | coe s =>
      have hlt' : s < r + c := by rwa [hs, EReal.coe_lt_coe_iff] at hlt
      have hle := hle_of s (hs ▸ le_rfl)
      rw [hsup, EReal.coe_le_coe_iff] at hle
      linarith

/-- Shifting an objective $\varphi$ by a constant $c \in \mathbb{R}$ shifts `stateSupEReal` by
`c` unconditionally in `EReal`. -/
theorem stateSupEReal_sub_const {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ) :
    stateSupEReal φ X = stateSupEReal (fun y ↦ φ y - c) X + (c : EReal) := by
  rw [stateSupEReal_def, stateSupEReal_def]
  rcases X.eq_empty_or_nonempty with rfl | hne
  · simp
  · have : Nonempty X := hne.to_subtype
    have h1 : sSup ((fun x ↦ (φ x : EReal)) '' X) = ⨆ x : X, (φ x.1 : EReal) := by
      rw [sSup_image]; simp [iSup_subtype]
    have h2 : sSup ((fun x ↦ ((φ x - c : ℝ) : EReal)) '' X) =
        ⨆ x : X, ((φ x.1 - c : ℝ) : EReal) := by
      rw [sSup_image]; simp [iSup_subtype]
    rw [h1, h2, ← iSup_add_coe]
    refine iSup_congr fun x ↦ ?_
    rw [← EReal.coe_add]
    congr 1
    ring

/-- Shifting an objective $\varphi$ by a constant $c$ shifts `dpcpDirectValEReal` by `c`. -/
theorem dpcpDirectValEReal_sub_const {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    dpcpDirectValEReal X_in T φ = dpcpDirectValEReal X_in T (fun y ↦ φ y - c) + (c : EReal) := by
  rw [dpcpDirectValEReal_def, dpcpDirectValEReal_def, ← iSup_add_coe]
  refine iSup_congr fun k ↦ ?_
  exact stateSupEReal_sub_const (φ ∘ T^[k]) X_in c

/-- Shift invariance of the extended-real DPCP optimal value (Section 2.1): shifting $\varphi$
to $\varphi - \varphi(0)$ shifts `dpcpDirectValEReal` by $\varphi(0)$. -/
theorem dpcpDirectValEReal_shift {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    dpcpDirectValEReal X_in T φ =
      dpcpDirectValEReal X_in T (fun y ↦ φ y - φ 0) + (φ 0 : EReal) :=
  dpcpDirectValEReal_sub_const X_in T φ (φ 0)

/-- Optimal solutions of $\mathrm{DPCP}(X^{\mathrm{in}}, T, \varphi)$ and
$\mathrm{DPCP}(X^{\mathrm{in}}, T, \varphi - \varphi(0))$ coincide (Section 2.1). -/
theorem isDPCPOptSol_shift {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    IsDPCPOptSol X_in T φ x k ↔ IsDPCPOptSol X_in T (fun y ↦ φ y - φ 0) x k := by
  simp only [isDPCPOptSol_iff, dpcpDirectValEReal_shift X_in T φ]
  refine and_congr_right fun _ ↦ ?_
  have h : (φ (T^[k] x) : EReal) = ((φ (T^[k] x) - φ 0 : ℝ) : EReal) + (φ 0 : EReal) := by
    rw [← EReal.coe_add]; ring_nf
  rw [h]
  exact ⟨fun heq ↦ add_coe_right_injective (φ 0) heq, fun heq ↦ congrArg (· + (φ 0 : EReal)) heq⟩

/-- When $X^{\mathrm{in}}$ is nonempty and $\varphi \circ T^{[k]}$ is bounded above on
$X^{\mathrm{in}}$, `stateSupEReal` equals the coercion of `stateSupOn`. -/
theorem stateSupEReal_eq_coe_stateSupOn {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hne : X.Nonempty) (hbdd : BddAbove (f '' X)) :
    stateSupEReal f X = (stateSupOn f X : EReal) := by
  rw [stateSupEReal_def, stateSupOn_def, coe_sSup_eq_sSup_coe (hne.image f) hbdd, Set.image_image]

/-- Shift invariance of static step values `dpcpStepVal` under boundedness from above. -/
theorem dpcpStepVal_shift {d : ℕ} {X_in : Set (EuclideanSpace ℝ (Fin d))}
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) {k : ℕ}
    (hne : X_in.Nonempty) (hbdd : BddAbove ((φ ∘ T^[k]) '' X_in)) :
    dpcpStepVal X_in T φ k = dpcpStepVal X_in T (fun y ↦ φ y - φ 0) k + φ 0 := by
  have hbdd' : BddAbove (((fun y ↦ φ y - φ 0) ∘ T^[k]) '' X_in) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M - φ 0, fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ sub_le_sub_right (hM ⟨x, hx, rfl⟩) (φ 0)⟩
  have h1 := stateSupEReal_eq_coe_stateSupOn hne hbdd
  have h2 := stateSupEReal_eq_coe_stateSupOn hne hbdd'
  have hsub := stateSupEReal_sub_const (φ ∘ T^[k]) X_in (φ 0)
  rw [h1, show (fun y ↦ (φ ∘ T^[k]) y - φ 0) = (fun y ↦ φ y - φ 0) ∘ T^[k] from rfl, h2,
    ← EReal.coe_add, EReal.coe_eq_coe_iff] at hsub
  simpa only [dpcpStepVal_apply, stateSupOn_apply] using hsub

/-- Under `HoldsMainAssum`, the direct extended-real optimal value of
$\mathrm{DPCP}(X^{\mathrm{in}}, T, \varphi)$ equals `seqSupEReal (dpcpStepVal X_in T φ)`. -/
theorem dpcpDirectValEReal_eq_seqSupEReal {d : ℕ} {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hmain : HoldsMainAssum X_in T φ) :
    dpcpDirectValEReal X_in T φ = seqSupEReal (dpcpStepVal X_in T φ) := by
  rw [holdsMainAssum_iff] at hmain
  rw [dpcpDirectValEReal_def, seqSupEReal_def]
  refine iSup_congr fun k ↦ ?_
  rw [stateSupEReal_eq_coe_stateSupOn hmain.1 (hmain.2 k)]
  simp only [dpcpStepVal_apply, stateSupOn_apply]

/-- `dpcpOptVal` equals `seqSup` of the step sequence `dpcpStepVal`. -/
theorem dpcpOptVal_eq_seqSup {d : ℕ} (X_in : Set (EuclideanSpace ℝ (Fin d)))
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    dpcpOptVal X_in T φ = seqSup (dpcpStepVal X_in T φ) := by
  rw [dpcpOptVal_def, seqSup_def]

/-- Under `HoldsMainAssum` and `dpcpStepVal X_in T φ ∈ bddAboveSeqSet`, the coercion of
`dpcpOptVal` equals `dpcpDirectValEReal`. -/
theorem coe_dpcpOptVal_eq_dpcpDirectValEReal {d : ℕ} {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hmain : HoldsMainAssum X_in T φ)
    (hbdd : dpcpStepVal X_in T φ ∈ bddAboveSeqSet) :
    (dpcpOptVal X_in T φ : EReal) = dpcpDirectValEReal X_in T φ := by
  rw [mem_bddAboveSeqSet_iff] at hbdd
  rw [dpcpOptVal_def, coe_sSup_eq_sSup_coe (Set.range_nonempty _) hbdd,
    ← Set.range_comp, sSup_range, dpcpDirectValEReal_eq_seqSupEReal hmain, seqSupEReal_def]
  rfl

/-- Shift invariance of `dpcpOptVal` under `HoldsMainAssum` and `dpcpStepVal ∈ bddAboveSeqSet`. -/
theorem dpcpOptVal_shift {d : ℕ} {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hmain : HoldsMainAssum X_in T φ)
    (hbdd : dpcpStepVal X_in T φ ∈ bddAboveSeqSet) :
    dpcpOptVal X_in T φ = dpcpOptVal X_in T (fun y ↦ φ y - φ 0) + φ 0 := by
  have hmain' : HoldsMainAssum X_in T (fun y ↦ φ y - φ 0) := by
    rw [holdsMainAssum_iff] at hmain ⊢
    refine ⟨hmain.1, fun k ↦ ?_⟩
    obtain ⟨M, hM⟩ := hmain.2 k
    exact ⟨M - φ 0, fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ sub_le_sub_right (hM ⟨x, hx, rfl⟩) (φ 0)⟩
  have hbdd' : dpcpStepVal X_in T (fun y ↦ φ y - φ 0) ∈ bddAboveSeqSet := by
    rw [mem_bddAboveSeqSet_iff] at hbdd ⊢
    obtain ⟨M, hM⟩ := hbdd
    refine ⟨M - φ 0, fun _ ⟨k, hk⟩ ↦ ?_⟩
    rw [holdsMainAssum_iff] at hmain
    have hshift := dpcpStepVal_shift T φ hmain.1 (hmain.2 k)
    have hk' := hM ⟨k, rfl⟩
    linarith
  have h1 := coe_dpcpOptVal_eq_dpcpDirectValEReal hmain hbdd
  have h2 := coe_dpcpOptVal_eq_dpcpDirectValEReal hmain' hbdd'
  have hsh := dpcpDirectValEReal_shift X_in T φ
  rw [← h1, ← h2, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hsh
  exact hsh

/-- Sufficient condition for `HoldsMainAssum`: $X^{\mathrm{in}}$ is nonempty
and bounded, $T$ maps bounded sets to bounded sets, and $\varphi$ is upper semicontinuous. -/
theorem holdsMainAssum_of_isBounded_upperSemicontinuous {d : ℕ}
    {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hne : X_in.Nonempty)
    (hX : Bornology.IsBounded X_in)
    (hT : ∀ s : Set (EuclideanSpace ℝ (Fin d)),
      Bornology.IsBounded s → Bornology.IsBounded (T '' s))
    (hφ : UpperSemicontinuous φ) :
    HoldsMainAssum X_in T φ := by
  rw [holdsMainAssum_iff]
  refine ⟨hne, fun k ↦ ?_⟩
  have hbk : Bornology.IsBounded (T^[k] '' X_in) := by
    induction k with
    | zero => simpa using hX
    | succ k ih =>
      have himg : T^[k + 1] '' X_in = T '' (T^[k] '' X_in) := by
        ext y; simp [Function.iterate_succ_apply']
      rw [himg]
      exact hT _ ih
  have hbdd : BddAbove (φ '' closure (T^[k] '' X_in)) :=
    (hφ.upperSemicontinuousOn _).bddAbove_of_isCompact hbk.isCompact_closure
  rw [Set.image_comp]
  exact hbdd.mono (Set.image_mono subset_closure)

/-- Lower bound for `prefixMax u K`: for every $j \le K$, $u_j \le \max_{0 \le i \le K} u_i$. -/
theorem le_prefixMax (u : ℕ → ℝ) {j K : ℕ} (h : j ≤ K) : u j ≤ prefixMax u K := by
  rw [prefixMax_def]
  exact Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

/-- Upper bound characterization for `prefixMax u K`. -/
theorem prefixMax_le_iff {u : ℕ → ℝ} {K : ℕ} {r : ℝ} :
    prefixMax u K ≤ r ↔ ∀ j ≤ K, u j ≤ r := by
  refine ⟨fun h j hj ↦ le_trans (le_prefixMax u hj) h, fun h ↦ ?_⟩
  rw [prefixMax_def]
  exact Finset.sup'_le _ _ fun j hj ↦ h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- `prefixMax u K` is attained at some index $j \le K$. -/
theorem exists_mem_prefixMax_eq (u : ℕ → ℝ) (K : ℕ) : ∃ j ≤ K, prefixMax u K = u j := by
  rw [prefixMax_def]
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_sup'
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩ u
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), heq⟩

/-- `prefixMax u` is monotone in $K$. -/
theorem prefixMax_mono (u : ℕ → ℝ) : Monotone (prefixMax u) := by
  intro a b hab
  rw [prefixMax_le_iff]
  exact fun j hj ↦ le_prefixMax u (hj.trans hab)

/-- `prefixMax u K` is bounded above by `seqSup u` whenever $u \in \Lambda$. -/
theorem prefixMax_le_seqSup {u : ℕ → ℝ} (hu : u ∈ bddAboveSeqSet) (K : ℕ) :
    prefixMax u K ≤ seqSup u := by
  rw [mem_bddAboveSeqSet_iff] at hu
  rw [seqSup_def, prefixMax_le_iff]
  exact fun j _ ↦ le_csSup hu ⟨j, rfl⟩

/-- Any sequence stopping integer $K$ dominates an element of `argmaxSeq u`. -/
theorem exists_le_argmaxSeq_of_isSeqStoppingInteger {u : ℕ → ℝ} {K : ℕ}
    (hK : IsSeqStoppingInteger u K) : ∃ k ≤ K, k ∈ argmaxSeq u := by
  rw [isSeqStoppingInteger_iff] at hK
  obtain ⟨k, hk, heq⟩ := exists_mem_prefixMax_eq u K
  refine ⟨k, hk, ?_⟩
  rw [mem_argmaxSeq_iff, seqSupEReal_def]
  have hs : ((u k : ℝ) : EReal) = ((sSup (Set.range u) : ℝ) : EReal) := by
    rw [← heq, ← hK.2]
  rw [hs, coe_sSup_eq_sSup_coe (Set.range_nonempty u) hK.1,
    show (((↑) : ℝ → EReal) '' Set.range u) = Set.range (fun n ↦ (u n : EReal)) by
      ext x; simp, sSup_range]

/-- Any index $K$ greater than or equal to a maximizer $k \in \mathrm{Argmax}(u)$ is a stopping
integer for $u \in \Lambda$. -/
theorem isSeqStoppingInteger_of_argmaxSeq_le {u : ℕ → ℝ} (hu : u ∈ bddAboveSeqSet)
    {k K : ℕ} (hk : k ∈ argmaxSeq u) (hkle : k ≤ K) : IsSeqStoppingInteger u K := by
  rw [mem_bddAboveSeqSet_iff] at hu
  rw [mem_argmaxSeq_iff, seqSupEReal_def,
    show (⨆ n : ℕ, (u n : EReal)) = sSup (((↑) : ℝ → EReal) '' Set.range u) by
      rw [← sSup_range]; congr 1; ext x; simp,
    ← coe_sSup_eq_sSup_coe (Set.range_nonempty u) hu, EReal.coe_eq_coe_iff] at hk
  rw [isSeqStoppingInteger_iff]
  refine ⟨hu, le_antisymm ?_ ?_⟩
  · rw [← hk]; exact le_prefixMax u hkle
  · rw [prefixMax_le_iff]
    exact fun j _ ↦ le_csSup hu ⟨j, rfl⟩

/-- Every stopping integer $K$ satisfies $\min \mathrm{Argmax}(u) \le K$. -/
theorem sInf_argmaxSeq_le_of_isSeqStoppingInteger {u : ℕ → ℝ} {K : ℕ}
    (hK : IsSeqStoppingInteger u K) : sInf (argmaxSeq u) ≤ K := by
  obtain ⟨k, hkK, hk⟩ := exists_le_argmaxSeq_of_isSeqStoppingInteger hK
  exact le_trans (Nat.sInf_le hk) hkK

/-- The smallest element of `argmaxSeq u` is a stopping integer whenever `argmaxSeq u` is nonempty
and $u \in \Lambda$. -/
theorem isSeqStoppingInteger_sInf_argmaxSeq {u : ℕ → ℝ} (hu : u ∈ bddAboveSeqSet)
    (hne : (argmaxSeq u).Nonempty) : IsSeqStoppingInteger u (sInf (argmaxSeq u)) :=
  isSeqStoppingInteger_of_argmaxSeq_le hu (Nat.sInf_mem hne) le_rfl

/-- If $K$ is a stopping integer for $\mathrm{DPCP}(X^{\mathrm{in}}, T, \varphi)$, then some step
$k \le K$ attains `dpcpOptVal`. -/
theorem exists_le_dpcpStepVal_eq_dpcpOptVal_of_isStoppingInteger {d : ℕ}
    {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {K : ℕ} (hK : IsStoppingInteger X_in T φ K) :
    ∃ k ≤ K, dpcpStepVal X_in T φ k = dpcpOptVal X_in T φ := by
  rw [isStoppingInteger_iff, isSeqStoppingInteger_iff] at hK
  obtain ⟨k, hkK, heq⟩ := exists_mem_prefixMax_eq (dpcpStepVal X_in T φ) K
  exact ⟨k, hkK, by rw [dpcpOptVal_def, hK.2, heq]⟩

/-- A pair $(x, k) \in X^{\mathrm{in}} \times \mathbb{N}$ with $k \in \mathrm{Argmax}(\nu)$ and
$\varphi(T^{[k]}(x)) = \nu_k$ is an optimal solution of $\mathrm{DPCP}(X^{\mathrm{in}}, T,
\varphi)$ under `HoldsMainAssum`. -/
theorem isDPCPOptSol_of_argmaxSeq {d : ℕ} {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hmain : HoldsMainAssum X_in T φ)
    {k : ℕ} (hk : k ∈ argmaxSeq (dpcpStepVal X_in T φ))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X_in)
    (heq : φ (T^[k] x) = dpcpStepVal X_in T φ k) :
    IsDPCPOptSol X_in T φ x k := by
  rw [isDPCPOptSol_iff, dpcpDirectValEReal_eq_seqSupEReal hmain]
  rw [mem_argmaxSeq_iff] at hk
  exact ⟨hx, by rw [heq, hk]⟩

/-- When $X^{\mathrm{in}}$ is compact and $\varphi \circ T^{[k]}$ is upper semicontinuous at a
maximizing step $k \in \mathrm{Argmax}(\nu)$, an optimal solution $(x, k)$ exists. -/
theorem exists_isDPCPOptSol_of_isCompact {d : ℕ} {X_in : Set (EuclideanSpace ℝ (Fin d))}
    {T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hmain : HoldsMainAssum X_in T φ)
    (hcomp : IsCompact X_in) {k : ℕ} (husc : UpperSemicontinuous (φ ∘ T^[k]))
    (hk : k ∈ argmaxSeq (dpcpStepVal X_in T φ)) :
    ∃ x ∈ X_in, IsDPCPOptSol X_in T φ x k := by
  have hne : X_in.Nonempty := (holdsMainAssum_iff.mp hmain).1
  obtain ⟨x, hx, hmax⟩ := (husc.upperSemicontinuousOn X_in).exists_isMaxOn hne hcomp
  refine ⟨x, hx, isDPCPOptSol_of_argmaxSeq hmain hk hx ?_⟩
  rw [dpcpStepVal_apply]
  exact le_antisymm (le_csSup ((holdsMainAssum_iff.mp hmain).2 k) ⟨x, hx, rfl⟩)
    (csSup_le (hne.image _) fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ hmax hy)

/-! ## 2. Sequence Extrema, Limsup, and Rank Sets (Section 3.1.1) -/

/-- Each term `(u n : EReal)` is bounded above by `seqSupEReal u`. -/
theorem coe_le_seqSupEReal (u : ℕ → ℝ) (n : ℕ) : (u n : EReal) ≤ seqSupEReal u := by
  rw [seqSupEReal_def]
  exact le_iSup (fun k ↦ (u k : EReal)) n

/-- `seqSupEReal u` is strictly greater than `⊥` for every real sequence `u : ℕ → ℝ`. -/
theorem seqSupEReal_ne_bot (u : ℕ → ℝ) : seqSupEReal u ≠ ⊥ := fun h ↦
  (EReal.bot_lt_coe (u 0)).not_ge (h ▸ coe_le_seqSupEReal u 0)

/-- For $u \in \Lambda$, `(seqSup u : EReal) = seqSupEReal u`. -/
theorem coe_seqSup_eq_seqSupEReal {u : ℕ → ℝ} (hu : u ∈ bddAboveSeqSet) :
    (seqSup u : EReal) = seqSupEReal u := by
  rw [mem_bddAboveSeqSet_iff] at hu
  rw [seqSup_def, seqSupEReal_def, coe_sSup_eq_sSup_coe (Set.range_nonempty u) hu,
    show (((↑) : ℝ → EReal) '' Set.range u) = Set.range (fun n ↦ (u n : EReal)) by
      ext x; simp, sSup_range]

/-- Characterization of $u \in \Lambda$ by `seqSupEReal u < ⊤`. -/
theorem seqSupEReal_lt_top_iff {u : ℕ → ℝ} : u ∈ bddAboveSeqSet ↔ seqSupEReal u < ⊤ := by
  refine ⟨fun hu ↦ (coe_seqSup_eq_seqSupEReal hu) ▸ EReal.coe_lt_top (seqSup u), fun hlt ↦ ?_⟩
  cases hs : seqSupEReal u using EReal.rec with
  | top => exact absurd (hs ▸ hlt) (lt_irrefl ⊤)
  | bot => exact absurd hs (seqSupEReal_ne_bot u)
  | coe r =>
    rw [mem_bddAboveSeqSet_iff]
    refine ⟨r, fun _ ⟨n, hn⟩ ↦ ?_⟩
    rw [← hn, ← EReal.coe_le_coe_iff, ← hs]
    exact coe_le_seqSupEReal u n

/-- Each term $u_n$ is bounded above by `seqSup u` when $u \in \Lambda$. -/
theorem le_seqSup {u : ℕ → ℝ} (hu : u ∈ bddAboveSeqSet) (n : ℕ) : u n ≤ seqSup u := by
  rw [← EReal.coe_le_coe_iff, coe_seqSup_eq_seqSupEReal hu]
  exact coe_le_seqSupEReal u n

/-- Upper-bound characterization of `seqSup u` for $u \in \Lambda$. -/
theorem seqSup_le_iff {u : ℕ → ℝ} (hu : u ∈ bddAboveSeqSet) {r : ℝ} :
    seqSup u ≤ r ↔ ∀ n : ℕ, u n ≤ r := by
  rw [← EReal.coe_le_coe_iff, coe_seqSup_eq_seqSupEReal hu, seqSupEReal_def]
  simp only [iSup_le_iff, EReal.coe_le_coe_iff]

/-- Every tail element $u_j$ ($j > k$) is bounded above by `tailSupEReal u k`. -/
theorem coe_le_tailSupEReal (u : ℕ → ℝ) {k j : ℕ} (hkj : k < j) :
    (u j : EReal) ≤ tailSupEReal u k := by
  rw [tailSupEReal_def]
  exact le_iSup (fun i : {i : ℕ // k < i} ↦ (u i.1 : EReal)) ⟨j, hkj⟩

/-- Upper-bound characterization of `tailSupEReal u k`. -/
theorem tailSupEReal_le_iff {u : ℕ → ℝ} {k : ℕ} {a : EReal} :
    tailSupEReal u k ≤ a ↔ ∀ j : ℕ, k < j → (u j : EReal) ≤ a := by
  rw [tailSupEReal_def, iSup_le_iff]
  exact ⟨fun h j hkj ↦ h ⟨j, hkj⟩, fun h ⟨j, hkj⟩ ↦ h j hkj⟩

/-- `tailSupEReal u` is antitone in the cutoff rank $k$. -/
theorem tailSupEReal_antitone (u : ℕ → ℝ) : Antitone (tailSupEReal u) := by
  intro a b hab
  rw [tailSupEReal_le_iff]
  exact fun j hbj ↦ coe_le_tailSupEReal u (lt_of_le_of_lt hab hbj)

/-- `tailSupEReal u k` is strictly greater than `⊥`. -/
theorem bot_lt_tailSupEReal (u : ℕ → ℝ) (k : ℕ) : ⊥ < tailSupEReal u k :=
  lt_of_lt_of_le (EReal.bot_lt_coe (u (k + 1))) (coe_le_tailSupEReal u (Nat.lt_succ_self k))

/-- `seqSupEReal u` splits at any cutoff $k$ into `max (prefixMax u k) (tailSupEReal u k)`. -/
theorem seqSupEReal_eq_max_prefixMax_tailSupEReal (u : ℕ → ℝ) (k : ℕ) :
    seqSupEReal u = max (prefixMax u k : EReal) (tailSupEReal u k) := by
  apply le_antisymm
  · rw [seqSupEReal_def, iSup_le_iff]
    intro n
    rcases le_or_gt n k with hnk | hkn
    · exact le_max_of_le_left (EReal.coe_le_coe_iff.mpr (le_prefixMax u hnk))
    · exact le_max_of_le_right (coe_le_tailSupEReal u hkn)
  · refine max_le ?_ (tailSupEReal_le_iff.mpr fun j _ ↦ coe_le_seqSupEReal u j)
    obtain ⟨j, _, heq⟩ := exists_mem_prefixMax_eq u k
    exact heq ▸ coe_le_seqSupEReal u j

private theorem tailSupEReal_eq_max_succ (u : ℕ → ℝ) (k : ℕ) :
    tailSupEReal u k = max (u (k + 1) : EReal) (tailSupEReal u (k + 1)) := by
  apply le_antisymm
  · rw [tailSupEReal_le_iff]
    intro j hkj
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkj) with rfl | hlt
    · exact le_max_left _ _
    · exact le_max_of_le_right (coe_le_tailSupEReal u hlt)
  · exact max_le (coe_le_tailSupEReal u (Nat.lt_succ_self k))
      (tailSupEReal_antitone u (Nat.le_succ k))

/-- `seqLimsup u` equals the infimum `⨅ k, tailSupEReal u k`. -/
theorem seqLimsup_eq_iInf_tailSupEReal (u : ℕ → ℝ) :
    seqLimsup u = ⨅ k : ℕ, tailSupEReal u k := by
  rw [seqLimsup_def, Filter.limsup_eq_iInf_iSup]
  apply le_antisymm
  · refine le_iInf fun k ↦ ?_
    have hs : Set.Ioi k ∈ (Filter.atTop : Filter ℕ) :=
      Filter.mem_atTop_sets.mpr ⟨k + 1, fun _ hm ↦ hm⟩
    refine le_trans (iInf_le _ (Set.Ioi k)) (iInf_le_of_le hs ?_)
    exact iSup₂_le fun j hj ↦ coe_le_tailSupEReal u hj
  · refine le_iInf fun s ↦ le_iInf fun hs ↦ ?_
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
    refine le_trans (iInf_le _ N) ?_
    rw [tailSupEReal_le_iff]
    exact fun j hj ↦ le_iSup₂_of_le j (hN j hj.le) le_rfl

/-- `seqLimsup u ≤ tailSupEReal u k` for every cutoff $k \in \mathbb{N}$. -/
theorem seqLimsup_le_tailSupEReal (u : ℕ → ℝ) (k : ℕ) :
    seqLimsup u ≤ tailSupEReal u k := by
  rw [seqLimsup_eq_iInf_tailSupEReal]
  exact iInf_le _ k

/-- `seqLimsup u ≤ seqSupEReal u` for every sequence $u : \mathbb{N} \to \mathbb{R}$. -/
theorem seqLimsup_le_seqSupEReal (u : ℕ → ℝ) : seqLimsup u ≤ seqSupEReal u := by
  refine le_trans (seqLimsup_le_tailSupEReal u 0) ?_
  rw [seqSupEReal_eq_max_prefixMax_tailSupEReal u 0]
  exact le_max_right _ _

/-- Proposition 1:
$u \in \Lambda \iff \limsup_{n \to +\infty} u_n < +\infty$. -/
theorem mem_bddAboveSeqSet_iff_seqLimsup_lt_top (u : ℕ → ℝ) :
    u ∈ bddAboveSeqSet ↔ seqLimsup u < ⊤ := by
  constructor
  · intro hu
    exact lt_of_le_of_lt (seqLimsup_le_seqSupEReal u) (seqSupEReal_lt_top_iff.mp hu)
  · intro hlt
    rw [seqLimsup_eq_iInf_tailSupEReal, iInf_lt_iff] at hlt
    obtain ⟨k, hk⟩ := hlt
    have hk_bot : tailSupEReal u k ≠ ⊥ := (bot_lt_tailSupEReal u k).ne'
    set m : ℝ := (tailSupEReal u k).toReal
    have hm : tailSupEReal u k = (m : EReal) := (EReal.coe_toReal hk.ne hk_bot).symm
    rw [mem_bddAboveSeqSet_iff]
    refine ⟨max (prefixMax u k) m, fun _ ⟨n, hn⟩ ↦ ?_⟩
    rw [← hn]
    rcases le_or_gt n k with hnk | hkn
    · exact le_max_of_le_left (le_prefixMax u hnk)
    · have hle := coe_le_tailSupEReal u hkn
      rw [hm, EReal.coe_le_coe_iff] at hle
      exact le_max_of_le_right hle

/-- Proposition 1, membership form in $\mathbb{R} \cup \{-\infty\}$. -/
theorem mem_bddAboveSeqSet_iff_seqLimsup_eq_bot_or_coe (u : ℕ → ℝ) :
    u ∈ bddAboveSeqSet ↔ seqLimsup u = ⊥ ∨ ∃ r : ℝ, seqLimsup u = (r : EReal) := by
  rw [mem_bddAboveSeqSet_iff_seqLimsup_lt_top]
  cases seqLimsup u using EReal.rec <;> simp

/-- `strictTailDomRanks u` is upward closed: if $k \in \Delta_u^s$ and $k \le m$, then
$m \in \Delta_u^s$. -/
theorem strictTailDomRanks_upward {u : ℕ → ℝ} {k m : ℕ}
    (hk : k ∈ strictTailDomRanks u) (hkm : k ≤ m) : m ∈ strictTailDomRanks u := by
  rw [mem_strictTailDomRanks_iff] at hk ⊢
  calc
    tailSupEReal u m ≤ tailSupEReal u k := tailSupEReal_antitone u hkm
    _ < (prefixMax u k : EReal) := hk
    _ ≤ (prefixMax u m : EReal) := EReal.coe_le_coe_iff.mpr (prefixMax_mono u hkm)

/-- Remark after `\label{eq:bigksu}`: $\mathbf{K}_u^s < +\infty \iff \Delta_u^s \ne \emptyset$. -/
theorem lastMaximizerRank_lt_top_iff (u : ℕ → ℝ) :
    lastMaximizerRank u < ⊤ ↔ (strictTailDomRanks u).Nonempty := by
  rw [lastMaximizerRank_def, lt_top_iff_ne_top]
  constructor
  · intro hne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hne
  · rintro ⟨k, hk⟩
    have hle : sInf (((↑) : ℕ → ℕ∞) '' strictTailDomRanks u) ≤ (k : ℕ∞) :=
      sInf_le ⟨k, hk, rfl⟩
    exact ne_of_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top k))

/-- When $\Delta_u^s$ is nonempty, $\mathbf{K}_u^s$ equals `(sInf (strictTailDomRanks u) : ℕ∞)`. -/
theorem lastMaximizerRank_eq_sInf {u : ℕ → ℝ} (hne : (strictTailDomRanks u).Nonempty) :
    lastMaximizerRank u = ((sInf (strictTailDomRanks u) : ℕ) : ℕ∞) := by
  rw [lastMaximizerRank_def]
  refine le_antisymm (sInf_le ⟨sInf (strictTailDomRanks u), Nat.sInf_mem hne, rfl⟩) (le_sInf ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact Nat.cast_le.mpr (Nat.sInf_le hk)

/-- When $\Delta_u^s$ is nonempty, there is $K \in \Delta_u^s$ with $\mathbf{K}_u^s = K$ and
$K \le j$ for all $j \in \Delta_u^s$. -/
theorem exists_lastMaximizerRank_eq_of_nonempty {u : ℕ → ℝ}
    (hne : (strictTailDomRanks u).Nonempty) :
    ∃ K : ℕ, lastMaximizerRank u = (K : ℕ∞) ∧ K ∈ strictTailDomRanks u ∧
      ∀ j ∈ strictTailDomRanks u, K ≤ j :=
  ⟨sInf (strictTailDomRanks u), lastMaximizerRank_eq_sInf hne, Nat.sInf_mem hne,
    fun _ hj ↦ Nat.sInf_le hj⟩

/-- Proposition 2(1): for $u \in \Lambda$,
$\Delta_u^s \ne \emptyset \iff \mathrm{R}_u^s \ne \emptyset$. -/
theorem strictTailDomRanks_nonempty_iff_strictLimsupRanks_nonempty {u : ℕ → ℝ}
    (_hu : u ∈ bddAboveSeqSet) :
    (strictTailDomRanks u).Nonempty ↔ (strictLimsupRanks u).Nonempty := by
  constructor
  · rintro ⟨k, hk⟩
    rw [mem_strictTailDomRanks_iff] at hk
    obtain ⟨j, _, heq⟩ := exists_mem_prefixMax_eq u k
    refine ⟨j, ?_⟩
    rw [mem_strictLimsupRanks_iff, ← heq]
    exact lt_of_le_of_lt (seqLimsup_le_tailSupEReal u k) hk
  · rintro ⟨k, hk⟩
    rw [mem_strictLimsupRanks_iff, seqLimsup_eq_iInf_tailSupEReal, iInf_lt_iff] at hk
    obtain ⟨m, hm⟩ := hk
    refine ⟨max m k, ?_⟩
    rw [mem_strictTailDomRanks_iff]
    calc
      tailSupEReal u (max m k) ≤ tailSupEReal u m := tailSupEReal_antitone u (le_max_left m k)
      _ < (u k : EReal) := hm
      _ ≤ (prefixMax u (max m k) : EReal) :=
        EReal.coe_le_coe_iff.mpr (le_prefixMax u (le_max_right m k))

/-- Proposition 2(2): for $u \in \Lambda$,
$\Delta_u^s = \emptyset \iff \sup_{k \in \mathbb{N}} u_k = \limsup_{n \to +\infty} u_n$. -/
theorem strictTailDomRanks_eq_empty_iff {u : ℕ → ℝ} (hu : u ∈ bddAboveSeqSet) :
    strictTailDomRanks u = ∅ ↔ seqSupEReal u = seqLimsup u := by
  constructor
  · intro hemp
    have hr : strictLimsupRanks u = ∅ := by
      rw [← Set.not_nonempty_iff_eq_empty] at hemp ⊢
      exact fun hne ↦ hemp ((strictTailDomRanks_nonempty_iff_strictLimsupRanks_nonempty hu).mpr hne)
    apply le_antisymm _ (seqLimsup_le_seqSupEReal u)
    rw [seqSupEReal_def, iSup_le_iff]
    intro k
    by_contra hlt
    have hk : k ∈ strictLimsupRanks u := by
      rw [mem_strictLimsupRanks_iff]
      exact not_le.mp hlt
    rw [hr] at hk
    exact hk
  · intro heq
    by_contra hne
    obtain ⟨j, hj⟩ := (strictTailDomRanks_nonempty_iff_strictLimsupRanks_nonempty hu).mp
      (Set.nonempty_iff_ne_empty.mpr hne)
    rw [mem_strictLimsupRanks_iff, ← heq] at hj
    exact hj.not_ge (coe_le_seqSupEReal u j)

/-- Proposition 2(2) in terms of real `seqSup u` for $u \in \Lambda$. -/
theorem coe_seqSup_eq_seqLimsup_iff {u : ℕ → ℝ} (hu : u ∈ bddAboveSeqSet) :
    strictTailDomRanks u = ∅ ↔ (seqSup u : EReal) = seqLimsup u := by
  rw [coe_seqSup_eq_seqSupEReal hu]
  exact strictTailDomRanks_eq_empty_iff hu

/-- For $u \in \Lambda$, $k \in \mathrm{Argmax}(u)$ iff $u_k = \sup_n u_n$. -/
theorem argmaxSeq_mem_eq_seqSup {u : ℕ → ℝ} (hu : u ∈ bddAboveSeqSet) {k : ℕ}
    (hk : k ∈ argmaxSeq u) : u k = seqSup u := by
  rw [mem_argmaxSeq_iff, ← coe_seqSup_eq_seqSupEReal hu, EReal.coe_eq_coe_iff] at hk
  exact hk

/-- Proposition 2(3): if $u \in \Lambda$ and $\Delta_u^s \ne \emptyset$,
then `argmaxSeq u` is nonempty and bounded above, and
$\mathbf{K}_u^s = \max \mathrm{Argmax}(u)$. -/
theorem lastMaximizerRank_eq_sSup_argmaxSeq {u : ℕ → ℝ} (_hu : u ∈ bddAboveSeqSet)
    (hne : (strictTailDomRanks u).Nonempty) :
    (argmaxSeq u).Nonempty ∧ BddAbove (argmaxSeq u) ∧
      lastMaximizerRank u = ((sSup (argmaxSeq u) : ℕ) : ℕ∞) := by
  obtain ⟨K, hKeq, hKmem, hKmin⟩ := exists_lastMaximizerRank_eq_of_nonempty hne
  rw [mem_strictTailDomRanks_iff] at hKmem
  have hprefix : prefixMax u K = u K := by
    cases K with
    | zero =>
      obtain ⟨j, hj, heq⟩ := exists_mem_prefixMax_eq u 0
      exact Nat.le_zero.mp hj ▸ heq
    | succ m =>
      have hm_not : m ∉ strictTailDomRanks u := fun hm ↦ Nat.not_succ_le_self m (hKmin m hm)
      rw [mem_strictTailDomRanks_iff, not_lt] at hm_not
      have hm_le : prefixMax u m ≤ u (m + 1) := by
        by_contra hlt
        have hlt' : (u (m + 1) : EReal) < (prefixMax u m : EReal) :=
          EReal.coe_lt_coe_iff.mpr (not_le.mp hlt)
        have hmax_eq : prefixMax u (m + 1) = prefixMax u m := by
          refine le_antisymm (prefixMax_le_iff.mpr fun j hj ↦ ?_) (prefixMax_mono u (Nat.le_succ m))
          rcases eq_or_lt_of_le hj with rfl | hjlt
          · exact (not_le.mp hlt).le
          · exact le_prefixMax u (Nat.lt_succ_iff.mp hjlt)
        rw [hmax_eq] at hKmem
        have htail_lt : tailSupEReal u m < (prefixMax u m : EReal) := by
          rw [tailSupEReal_eq_max_succ]; exact max_lt hlt' hKmem
        exact htail_lt.not_ge hm_not
      refine le_antisymm (prefixMax_le_iff.mpr fun j hj ↦ ?_) (le_prefixMax u le_rfl)
      rcases eq_or_lt_of_le hj with rfl | hjlt
      · exact le_rfl
      · exact le_trans (le_prefixMax u (Nat.lt_succ_iff.mp hjlt)) hm_le
  rw [hprefix] at hKmem
  have hKargmax : K ∈ argmaxSeq u := by
    rw [mem_argmaxSeq_iff, seqSupEReal_eq_max_prefixMax_tailSupEReal u K, hprefix]
    exact (max_eq_left hKmem.le).symm
  have hKmax : ∀ j ∈ argmaxSeq u, j ≤ K := by
    intro j hj
    rw [mem_argmaxSeq_iff] at hj
    by_contra hgt
    have hlt := calc
      (u j : EReal) ≤ tailSupEReal u K := coe_le_tailSupEReal u (not_le.mp hgt)
      _ < (u K : EReal) := hKmem
      _ ≤ seqSupEReal u := coe_le_seqSupEReal u K
    exact hlt.ne hj
  have hsSup : sSup (argmaxSeq u) = K :=
    le_antisymm (csSup_le ⟨K, hKargmax⟩ hKmax) (le_csSup ⟨K, hKmax⟩ hKargmax)
  exact ⟨⟨K, hKargmax⟩, ⟨K, hKmax⟩, by rw [hKeq, hsSup]⟩

/-- Convenient extraction of Proposition 2(3): under $u \in \Lambda$ and
$\Delta_u^s \ne \emptyset$, $\mathbf{K}_u^s$ is finite, attains `seqSup`, bounds `argmaxSeq u`,
and is a stopping integer. -/
theorem exists_lastMaximizerRank_argmaxSeq {u : ℕ → ℝ} (hu : u ∈ bddAboveSeqSet)
    (hne : (strictTailDomRanks u).Nonempty) :
    ∃ K : ℕ, lastMaximizerRank u = (K : ℕ∞) ∧ K ∈ argmaxSeq u ∧
      (∀ j ∈ argmaxSeq u, j ≤ K) ∧ IsSeqStoppingInteger u K := by
  obtain ⟨hneA, hbddA, hKeq⟩ := lastMaximizerRank_eq_sSup_argmaxSeq hu hne
  set K := sSup (argmaxSeq u)
  have hKmem : K ∈ argmaxSeq u := Nat.sSup_mem hneA hbddA
  exact ⟨K, hKeq, hKmem, fun j hj ↦ le_csSup hbddA hj,
    isSeqStoppingInteger_of_argmaxSeq_le hu hKmem le_rfl⟩

/-! ## 3. Comparison Envelopes `omegaUnitSet`, `gammaPairs`, and Theorem 1 (Section 3.1.2) -/

/-- For $h \in \Omega([0, 1])$, $h(0) < h(1)$. -/
theorem omegaUnitSet_zero_lt_one {h : ℝ → ℝ} (hh : h ∈ omegaUnitSet) : h 0 < h 1 :=
  (mem_omegaUnitSet_iff.mp hh).2 (by simp) (by simp) (by norm_num)

/-- For $h \in \Omega([0, 1])$, the image $h([0, 1])$ equals $[h(0), h(1)]$. -/
theorem omegaUnitSet_image_Icc {h : ℝ → ℝ} (hh : h ∈ omegaUnitSet) :
    h '' Set.Icc 0 1 = Set.Icc (h 0) (h 1) := by
  rw [mem_omegaUnitSet_iff] at hh
  refine le_antisymm ?_ (intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hh.1)
  rintro _ ⟨s, hs, rfl⟩
  exact ⟨hh.2.monotoneOn (by simp) hs hs.1, hh.2.monotoneOn hs (by simp) hs.2⟩

/-- For $h \in \Omega([0, 1])$ and $y \in [h(0), h(1)]$, `omegaInv h y` lies in $[0, 1]$ and
satisfies $h(h^{-1}(y)) = y$. -/
theorem omegaInv_mem_Icc_and_apply {h : ℝ → ℝ} (hh : h ∈ omegaUnitSet) {y : ℝ}
    (hy : y ∈ Set.Icc (h 0) (h 1)) :
    omegaInv h y ∈ Set.Icc 0 1 ∧ h (omegaInv h y) = y := by
  have himg : ∃ s ∈ Set.Icc (0 : ℝ) 1, h s = y := by
    rw [← omegaUnitSet_image_Icc hh] at hy
    exact hy
  rw [omegaInv_def]
  split_ifs
  exact Classical.choose_spec himg

/-- For $h \in \Omega([0, 1])$ and $s \in [0, 1]$, $h^{-1}(h(s)) = s$. -/
theorem omegaInv_apply_eq_self {h : ℝ → ℝ} (hh : h ∈ omegaUnitSet) {s : ℝ}
    (hs : s ∈ Set.Icc 0 1) : omegaInv h (h s) = s := by
  have hy : h s ∈ Set.Icc (h 0) (h 1) := by
    rw [← omegaUnitSet_image_Icc hh]
    exact ⟨s, hs, rfl⟩
  obtain ⟨hs', heq⟩ := omegaInv_mem_Icc_and_apply hh hy
  exact (mem_omegaUnitSet_iff.mp hh).2.injOn hs' hs heq

/-- For $h \in \Omega([0, 1])$, $h^{-1}(h(0)) = 0$. -/
theorem omegaInv_map_zero {h : ℝ → ℝ} (hh : h ∈ omegaUnitSet) : omegaInv h (h 0) = 0 :=
  omegaInv_apply_eq_self hh (by simp)

/-- For $h \in \Omega([0, 1])$, $h^{-1}(h(1)) = 1$. -/
theorem omegaInv_map_one {h : ℝ → ℝ} (hh : h ∈ omegaUnitSet) : omegaInv h (h 1) = 1 :=
  omegaInv_apply_eq_self hh (by simp)

/-- For $h \in \Omega([0, 1])$, $h^{-1}$ is strictly increasing on $[h(0), h(1)]$. -/
theorem omegaInv_strictMonoOn {h : ℝ → ℝ} (hh : h ∈ omegaUnitSet) :
    StrictMonoOn (omegaInv h) (Set.Icc (h 0) (h 1)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  obtain ⟨hs₁, heq₁⟩ := omegaInv_mem_Icc_and_apply hh hy₁
  obtain ⟨hs₂, heq₂⟩ := omegaInv_mem_Icc_and_apply hh hy₂
  rcases lt_trichotomy (omegaInv h y₁) (omegaInv h y₂) with h | h | h
  · exact h
  · rw [h, heq₂] at heq₁
    exact absurd heq₁.symm hlt.ne
  · have hmono := (mem_omegaUnitSet_iff.mp hh).2 hs₂ hs₁ h
    rw [heq₁, heq₂] at hmono
    exact absurd hlt (lt_asymm hmono)

/-- For $h \in \Omega([0, 1])$, $h^{-1}$ is continuous on $[h(0), h(1)]$. -/
theorem omegaInv_continuousOn {h : ℝ → ℝ} (hh : h ∈ omegaUnitSet) :
    ContinuousOn (omegaInv h) (Set.Icc (h 0) (h 1)) := by
  have hsm := omegaInv_strictMonoOn hh
  let e : Set.Icc (h 0) (h 1) ≃o Set.Icc (0 : ℝ) 1 :=
    { toFun := fun y ↦ ⟨omegaInv h y.1, (omegaInv_mem_Icc_and_apply hh y.2).1⟩
      invFun := fun s ↦ ⟨h s.1, by rw [← omegaUnitSet_image_Icc hh]; exact ⟨s.1, s.2, rfl⟩⟩
      left_inv := fun y ↦ Subtype.ext (omegaInv_mem_Icc_and_apply hh y.2).2
      right_inv := fun s ↦ Subtype.ext (omegaInv_apply_eq_self hh s.2)
      map_rel_iff' := fun {y₁ y₂} ↦ hsm.le_iff_le y₁.2 y₂.2 }
  have hcont : Continuous (fun y : Set.Icc (h 0) (h 1) ↦ omegaInv h y.1) :=
    continuous_subtype_val.comp e.continuous
  exact continuousOn_iff_continuous_domRestrict.mpr hcont

/-- If $h \in \Omega([0, 1])$ and $h(0) < y \le h(1)$, then $0 < h^{-1}(y)$ and
$h^{-1}(y) \le 1$. -/
theorem omegaInv_pos_of_lt {h : ℝ → ℝ} (hh : h ∈ omegaUnitSet) {y : ℝ}
    (hy0 : h 0 < y) (hy1 : y ≤ h 1) : 0 < omegaInv h y := by
  have hlt := omegaInv_strictMonoOn hh ⟨le_rfl, (omegaUnitSet_zero_lt_one hh).le⟩
    ⟨hy0.le, hy1⟩ hy0
  simpa only [omegaInv_map_zero hh] using hlt

/-- If $h \in \Omega([0, 1])$ and $h(0) \le y < h(1)$, then $h^{-1}(y) < 1$. -/
theorem omegaInv_lt_one_of_lt {h : ℝ → ℝ} (hh : h ∈ omegaUnitSet) {y : ℝ}
    (hy0 : h 0 ≤ y) (hy1 : y < h 1) : omegaInv h y < 1 := by
  have hlt := omegaInv_strictMonoOn hh ⟨hy0, hy1.le⟩
    ⟨(omegaUnitSet_zero_lt_one hh).le, le_rfl⟩ hy1
  simpa only [omegaInv_map_one hh] using hlt

/-- If $h \in \Omega([0, 1])$ and $h(0) \le y \le h(1)$, then $h^{-1}(y) \le 1$. -/
theorem omegaInv_le_one_of_le {h : ℝ → ℝ} (hh : h ∈ omegaUnitSet) {y : ℝ}
    (hy0 : h 0 ≤ y) (hy1 : y ≤ h 1) : omegaInv h y ≤ 1 :=
  (omegaInv_mem_Icc_and_apply hh ⟨hy0, hy1⟩).1.2

/-- The pointwise minimum of two functions in $\Omega([0, 1])$ belongs to $\Omega([0, 1])$. -/
theorem omegaUnitSet_min {g h : ℝ → ℝ} (hg : g ∈ omegaUnitSet) (hh : h ∈ omegaUnitSet) :
    (fun s ↦ min (g s) (h s)) ∈ omegaUnitSet := by
  rw [mem_omegaUnitSet_iff] at hg hh ⊢
  refine ⟨hg.1.inf hh.1, fun x hx y hy hxy ↦ ?_⟩
  exact lt_min_iff.mpr ⟨min_lt_iff.mpr (Or.inl (hg.2 hx hy hxy)),
    min_lt_iff.mpr (Or.inr (hh.2 hx hy hxy))⟩

/-- Any positive-slope affine map $s \mapsto a s + c$ ($a > 0$) belongs to $\Omega([0, 1])$. -/
theorem omegaUnitSet_affine {a : ℝ} (ha : 0 < a) (c : ℝ) :
    (fun s ↦ a * s + c) ∈ omegaUnitSet := by
  rw [mem_omegaUnitSet_iff]
  refine ⟨((continuous_const.mul continuous_id).add continuous_const).continuousOn,
    fun x _ y _ hxy ↦ by nlinarith⟩

/-- Every pair $(h, \beta) \in \Gamma(u)$ implies $u \in \Lambda$ with upper bound $h(1)$. -/
theorem gammaPairs_bddAbove {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ} (hp : (h, β) ∈ gammaPairs u) :
    u ∈ bddAboveSeqSet := by
  rw [mem_gammaPairs_iff] at hp
  rw [mem_bddAboveSeqSet_iff]
  refine ⟨h 1, fun _ ⟨k, hk⟩ ↦ ?_⟩
  rw [← hk]
  have hpow : β ^ k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg hp.2.1.1.le k, pow_le_one₀ hp.2.1.1.le hp.2.1.2.le⟩
  exact le_trans (hp.2.2 k) ((mem_omegaUnitSet_iff.mp hp.1).2.monotoneOn hpow (by simp) hpow.2)

/-- Every $h \in \Gamma_{\mathrm{fun}}(u)$ implies $u \in \Lambda$. -/
theorem gammaFuns_bddAbove {u : ℕ → ℝ} {h : ℝ → ℝ} (hh : h ∈ gammaFuns u) :
    u ∈ bddAboveSeqSet := by
  obtain ⟨_, _, hp⟩ := mem_gammaFuns_iff.mp hh
  exact gammaPairs_bddAbove hp

/-- Proposition 3(1): for $h \in \Gamma_{\mathrm{fun}}(u)$,
$\limsup_{k \to +\infty} u_k \le h(0)$. -/
theorem seqLimsup_le_of_mem_gammaFuns {u : ℕ → ℝ} {h : ℝ → ℝ} (hh : h ∈ gammaFuns u) :
    seqLimsup u ≤ (h 0 : EReal) := by
  obtain ⟨β, hβ, hp⟩ := mem_gammaFuns_iff.mp hh
  rw [mem_gammaPairs_iff, mem_omegaUnitSet_iff] at hp
  have hpow : Filter.Tendsto (fun k : ℕ ↦ β ^ k) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hβ.1.le hβ.2
  have hmem : ∀ k : ℕ, β ^ k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    ⟨pow_nonneg hβ.1.le k, pow_le_one₀ hβ.1.le hβ.2.le⟩
  have htend : Filter.Tendsto (fun k : ℕ ↦ h (β ^ k)) Filter.atTop (𝓝 (h 0)) :=
    (hp.1.1 0 (by simp)).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      _ hpow (Filter.Eventually.of_forall hmem))
  rw [← EReal.le_of_forall_lt_iff_le]
  intro r hr
  rw [EReal.coe_lt_coe_iff] at hr
  have hev : ∀ᶠ k : ℕ in Filter.atTop, h (β ^ k) < r := htend.eventually (gt_mem_nhds hr)
  rw [seqLimsup_def]
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev] with k hk
  exact EReal.coe_le_coe_iff.mpr (le_trans (hp.2.2 k) hk.le)

/-- Proposition 3(2): for $h \in \Gamma_{\mathrm{fun}}(u)$,
$u_k < h(1)$ for all $k > 0$ and $u_0 \le h(1)$. -/
theorem lt_map_one_of_mem_gammaFuns {u : ℕ → ℝ} {h : ℝ → ℝ} (hh : h ∈ gammaFuns u) :
    (∀ k : ℕ, 0 < k → u k < h 1) ∧ u 0 ≤ h 1 := by
  obtain ⟨β, hβ, hp⟩ := mem_gammaFuns_iff.mp hh
  rw [mem_gammaPairs_iff, mem_omegaUnitSet_iff] at hp
  refine ⟨fun k hk ↦ ?_, by simpa using hp.2.2 0⟩
  have hpow : β ^ k ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨pow_nonneg hβ.1.le k, pow_le_one₀ hβ.1.le hβ.2.le⟩
  exact lt_of_le_of_lt (hp.2.2 k) (hp.1.2 hpow (by simp) (pow_lt_one₀ hβ.1.le hβ.2 hk.ne'))

/-- Proposition 3(3): if $h \in \Gamma_{\mathrm{fun}}(u)$ and $u_0 = h(1)$, then
$u_0 = \sup_{k \in \mathbb{N}} u_k$ and $0$ is a stopping integer. -/
theorem eq_seqSup_of_zero_eq_map_one {u : ℕ → ℝ} {h : ℝ → ℝ} (hh : h ∈ gammaFuns u)
    (h0 : u 0 = h 1) : u 0 = seqSup u ∧ IsSeqStoppingInteger u 0 := by
  have hu := gammaFuns_bddAbove hh
  have hlt := lt_map_one_of_mem_gammaFuns hh
  have hle : ∀ k : ℕ, u k ≤ u 0 := fun k ↦ by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact le_rfl
    · exact (hlt.1 k hk).le.trans h0.ge
  have hsup : u 0 = seqSup u := le_antisymm (le_seqSup hu 0) ((seqSup_le_iff hu).mpr hle)
  have hmax0 : 0 ∈ argmaxSeq u := by
    rw [mem_argmaxSeq_iff, ← coe_seqSup_eq_seqSupEReal hu, hsup]
  exact ⟨hsup, isSeqStoppingInteger_of_argmaxSeq_le hu hmax0 le_rfl⟩

/-- Proposition 4: $u \in \Lambda \iff \Gamma(u) \ne \emptyset$. -/
theorem mem_bddAboveSeqSet_iff_gammaPairs_nonempty (u : ℕ → ℝ) :
    u ∈ bddAboveSeqSet ↔ (gammaPairs u).Nonempty := by
  constructor
  · intro hu
    refine ⟨(fun s ↦ s + seqSup u, 1 / 2), ?_⟩
    rw [mem_gammaPairs_iff]
    refine ⟨?_, ⟨by norm_num, by norm_num⟩, fun k ↦ ?_⟩
    · simpa using omegaUnitSet_affine (by norm_num : (0 : ℝ) < 1) (seqSup u)
    · have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
      linarith [le_seqSup hu k]
  · rintro ⟨⟨_, _⟩, hp⟩
    exact gammaPairs_bddAbove hp

/-- Remark after Definition 2: if $h$ is useful for $u$, then
$\mathrm{R}_u^s \ne \emptyset$. -/
theorem strictLimsupRanks_nonempty_of_isUsefulFun {u : ℕ → ℝ} {h : ℝ → ℝ}
    (huse : IsUsefulFun u h) : (strictLimsupRanks u).Nonempty := by
  rw [isUsefulFun_iff] at huse
  obtain ⟨k, hk⟩ := huse.2
  rw [mem_residualRanks_iff] at hk
  refine ⟨k, ?_⟩
  rw [mem_strictLimsupRanks_iff]
  exact lt_of_le_of_lt (seqLimsup_le_of_mem_gammaFuns huse.1) (EReal.coe_lt_coe_iff.mpr hk)

/-- Any useful pair $(h, \beta)$ for $u$ implies $u \in \Lambda$. -/
theorem IsUsefulPair.bddAbove {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ} (hp : IsUsefulPair u h β) :
    u ∈ bddAboveSeqSet :=
  gammaPairs_bddAbove (isUsefulPair_iff.mp hp).1

/-- Any useful pair $(h, \beta)$ for $u$ implies $\mathrm{R}_u^s \ne \emptyset$. -/
theorem IsUsefulPair.strictLimsupRanks_nonempty {u : ℕ → ℝ} {h : ℝ → ℝ} {β : ℝ}
    (hp : IsUsefulPair u h β) : (strictLimsupRanks u).Nonempty := by
  rw [isUsefulPair_iff] at hp
  have hf : IsUsefulFun u h := by
    rw [isUsefulFun_iff, mem_gammaFuns_iff]
    exact ⟨⟨β, (mem_gammaPairs_iff.mp hp.1).2.1, hp.1⟩, hp.2⟩
  exact strictLimsupRanks_nonempty_of_isUsefulFun hf

/-- Theorem 1 (`\label{funatt}`, existence of a useful optimal affine function): if $u \in \Lambda$
and $\mathrm{R}_u^s \ne \emptyset$, there exist $a > 0$, $b \in (0, 1)$, and $c \in \mathbb{R}$
with $\{k \mid u_k > c\}$ nonempty, $u_k \le a b^k + c$ for all $k$, and
$u_{\mathbf{K}_u^s} = a b^{\mathbf{K}_u^s} + c$. -/
theorem exists_useful_optimal_affine {u : ℕ → ℝ} (hu : u ∈ bddAboveSeqSet)
    (hr : (strictLimsupRanks u).Nonempty) :
    ∃ a > 0, ∃ b ∈ Set.Ioo (0 : ℝ) 1, ∃ c : ℝ,
      {k : ℕ | c < u k}.Nonempty ∧
      (∀ k : ℕ, u k ≤ a * b ^ k + c) ∧
      ∃ K : ℕ, lastMaximizerRank u = (K : ℕ∞) ∧ u K = a * b ^ K + c := by
  have hne : (strictTailDomRanks u).Nonempty :=
    (strictTailDomRanks_nonempty_iff_strictLimsupRanks_nonempty hu).mpr hr
  obtain ⟨K, hKeq, hKarg, _, _⟩ := exists_lastMaximizerRank_argmaxSeq hu hne
  have hKdom : K ∈ strictTailDomRanks u := by
    obtain ⟨K', hKeq', hKmem', _⟩ := exists_lastMaximizerRank_eq_of_nonempty hne
    rw [hKeq] at hKeq'
    have hKK' : K = K' := WithTop.coe_injective hKeq'
    rwa [hKK']
  rw [mem_strictTailDomRanks_iff] at hKdom
  have huK_eq : u K = seqSup u := argmaxSeq_mem_eq_seqSup hu hKarg
  have hpre_eq : prefixMax u K = u K :=
    le_antisymm (huK_eq ▸ prefixMax_le_seqSup hu K) (le_prefixMax u le_rfl)
  rw [hpre_eq] at hKdom
  have hbot : tailSupEReal u K ≠ ⊥ := (bot_lt_tailSupEReal u K).ne'
  have htop : tailSupEReal u K ≠ ⊤ := (lt_of_lt_of_le hKdom (EReal.coe_lt_top (u K)).le).ne
  set m : ℝ := (tailSupEReal u K).toReal
  have hm_coe : (m : EReal) = tailSupEReal u K := EReal.coe_toReal htop hbot
  have hm_lt : m < u K := by rwa [← EReal.coe_lt_coe_iff, hm_coe]
  have hm_tail : ∀ j : ℕ, K < j → u j ≤ m := fun j hKj ↦ by
    rw [← EReal.coe_le_coe_iff, hm_coe]
    exact coe_le_tailSupEReal u hKj
  set c : ℝ := (m + u K) / 2
  set b : ℝ := 1 / 2
  set a : ℝ := (u K - c) * 2 ^ K
  have huc : 0 < u K - c := by dsimp [c]; linarith
  have ha : 0 < a := mul_pos huc (by positivity)
  have hb : b ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcm : m < c := by dsimp [c]; linarith
  have hcuK : c < u K := by dsimp [c]; linarith
  refine ⟨a, ha, b, hb, c, ⟨K, hcuK⟩, fun k ↦ ?_, K, hKeq, ?_⟩
  · rcases le_or_gt k K with hkK | hKk
    · have hpow : (1 : ℝ) ≤ 2 ^ K * (1 / 2 : ℝ) ^ k := by
        have h1 : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        have h2 : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hkK
        calc
          (1 : ℝ) = 2 ^ k * (1 / 2 : ℝ) ^ k := h1.symm
          _ ≤ 2 ^ K * (1 / 2 : ℝ) ^ k := by gcongr
      have hmul : u K - c ≤ a * b ^ k := by
        dsimp [a, b]; rw [mul_assoc]; exact le_mul_of_one_le_right huc.le hpow
      have huk : u k ≤ u K := huK_eq ▸ le_seqSup hu k
      linarith
    · have hpos : 0 < a * b ^ k := mul_pos ha (pow_pos hb.1 k)
      linarith [hm_tail k hKk]
  · dsimp [a, b]; rw [mul_assoc, ← mul_pow]; norm_num

/-- Corollary 1: if $u \in \Lambda$ and $\mathrm{R}_u^s \ne \emptyset$, there
exists a useful pair $(h, \beta) \in \Gamma(u)$ attaining $u_{\mathbf{K}_u^s} =
h(\beta^{\mathbf{K}_u^s})$. -/
theorem exists_usefulPair_attaining_lastMaximizerRank {u : ℕ → ℝ} (hu : u ∈ bddAboveSeqSet)
    (hr : (strictLimsupRanks u).Nonempty) :
    ∃ (h : ℝ → ℝ) (β : ℝ) (K : ℕ),
      IsUsefulPair u h β ∧ lastMaximizerRank u = (K : ℕ∞) ∧ u K = h (β ^ K) := by
  obtain ⟨a, ha, b, hb, c, ⟨k₀, hk₀⟩, hle, K, hKeq, hKatt⟩ :=
    exists_useful_optimal_affine hu hr
  refine ⟨fun s ↦ a * s + c, b, K, ?_, hKeq, hKatt⟩
  rw [isUsefulPair_iff, mem_gammaPairs_iff]
  refine ⟨⟨omegaUnitSet_affine ha c, hb, hle⟩, ⟨k₀, ?_⟩⟩
  rw [mem_residualRanks_iff]
  simpa using hk₀

/-- Proposition 5: for $u \in \Lambda$,
$\mathrm{R}_u^s \ne \emptyset \iff \exists h,\ \mathrm{IsUsefulFun}(u, h)$. -/
theorem strictLimsupRanks_nonempty_iff_exists_isUsefulFun {u : ℕ → ℝ}
    (hu : u ∈ bddAboveSeqSet) :
    (strictLimsupRanks u).Nonempty ↔ ∃ h : ℝ → ℝ, IsUsefulFun u h := by
  constructor
  · intro hr
    obtain ⟨h, β, _, hp, _, _⟩ := exists_usefulPair_attaining_lastMaximizerRank hu hr
    rw [isUsefulPair_iff] at hp
    refine ⟨h, ?_⟩
    rw [isUsefulFun_iff, mem_gammaFuns_iff]
    exact ⟨⟨β, (mem_gammaPairs_iff.mp hp.1).2.1, hp.1⟩, hp.2⟩
  · rintro ⟨h, huse⟩
    exact strictLimsupRanks_nonempty_of_isUsefulFun huse

end Papers.arxiv_2509_24689
