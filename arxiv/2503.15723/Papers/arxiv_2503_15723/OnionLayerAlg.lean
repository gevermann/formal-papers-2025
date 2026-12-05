module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lee, Francisco Pernice, Amit
   Rajaraman, Ilias Zadik, "The Fundamental Limits of Recovering Planted Subgraphs",
   arXiv:2503.15723v1, https://arxiv.org/abs/2503.15723v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15723.OnionFlow

/-!
# Exact Onion-Layer Sequence via Picard–Queyranne Search (`arxiv-2503.15723`)

Constructs the discrete ratio search `pqBestStep`, `pqBestRun`, `pqBestW` and iterated layer
mask sequence `onionMaskSeq`, proving exact equivalence (`onionMaskSeq_spec`) with
`onionLayer H t` for `t ≤ onionLength H` and stabilization for `onionLength H ≤ t`.

## Main declarations

- `Papers.«arxiv-2503.15723».pqBestStep`, `pqBestRun`, `pqBestW`, `pqBestW_spec`
- `Papers.«arxiv-2503.15723».onionMaskStep`, `onionMaskSeq`, `onionLength_le_n`,
  `onionMaskSeq_spec`

## Source correspondence

- `non-sparse_iz.tex:194` (`lem:onion-universality`(c)), `appendix_iz.tex:134-181`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_15723

open Computability SimpleGraph
open scoped ENNReal

section OnionSequence

/-- One search step over candidate integer density ratios `a / b` (`a = pIdx / n + 1`,
`b = pIdx % n + 1`), keeping the maximum ratio yielding a nonempty augmentation. -/
def pqBestStep (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) (pIdx : ℕ)
    (st : ℕ × ℕ × (ℕ → Bool)) : ℕ × ℕ × (ℕ → Bool) :=
  let a := pIdx / n + 1
  let b := pIdx % n + 1
  let w := pqOptW n adj U a b
  if ((List.range n).any fun v ↦ w v) && decide (st.1 * b < a * st.2.1) then (a, b, w) else st

lemma pqBestStep_def (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) (pIdx : ℕ)
    (st : ℕ × ℕ × (ℕ → Bool)) :
    pqBestStep n adj U pIdx st =
      let a := pIdx / n + 1
      let b := pIdx % n + 1
      let w := pqOptW n adj U a b
      if ((List.range n).any fun v ↦ w v) && decide (st.1 * b < a * st.2.1) then (a, b, w)
      else st := rfl

/-- Runs `m` steps of `pqBestStep` from `(0, 1, fun _ ↦ false)`. -/
def pqBestRun (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) : ℕ → ℕ × ℕ × (ℕ → Bool)
  | 0 => (0, 1, fun _ ↦ false)
  | m + 1 => pqBestStep n adj U m (pqBestRun n adj U m)

@[simp]
lemma pqBestRun_zero (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) :
    pqBestRun n adj U 0 = (0, 1, fun _ ↦ false) := rfl

lemma pqBestRun_succ (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) (m : ℕ) :
    pqBestRun n adj U (m + 1) = pqBestStep n adj U m (pqBestRun n adj U m) := rfl

/-- Best vertex augmentation mask found across `n * n * n` integer ratio queries. -/
def pqBestW (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) : ℕ → Bool :=
  (pqBestRun n adj U (n * n * n)).2.2

lemma pqBestW_def (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) :
    pqBestW n adj U = (pqBestRun n adj U (n * n * n)).2.2 := rfl

private noncomputable def onionNextWmax {n : ℕ} (H : SimpleGraph (Fin n)) (t : ℕ)
    (U : ℕ → Bool) (v : ℕ) : Bool :=
  by classical exact if h : v < n then decide (⟨v, h⟩ ∈ (onionLayer H (t + 1)).support) && !(U v)
    else false

private lemma pqOptW_char {n : ℕ} (H : SimpleGraph (Fin n)) {t : ℕ} (ht : t < onionLength H)
    {U : ℕ → Bool} (hU : ∀ v : Fin n, U v.1 = true ↔ v ∈ (onionLayer H t).support)
    {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ n) :
    let a₀ := (onionLayer H (t + 1) \ onionLayer H t).edgeSet.ncard
    let b₀ := ((onionLayer H (t + 1)).support \ (onionLayer H t).support).ncard
    let W := pqOptW n (adjH n H) U a b
    (((List.range n).any fun v ↦ W v) = true → a * b₀ ≤ a₀ * b) ∧
    (a * b₀ = a₀ * b → W = onionNextWmax H t U) := by
  classical
  dsimp only
  have hT_ind : induceMask n H U = onionLayer H t := by
    ext u v; simp only [induceMask_adj, hU u, hU v]
    exact ⟨fun ⟨h, hu, hv⟩ ↦ onionLayer_isInduced H t ht.le u v h hu hv,
      fun h ↦ ⟨onionLayer_le H t h, ⟨v, h⟩, ⟨u, h.symm⟩⟩⟩
  have hmax := onionLayer_isMaximalRhoMaximizer ht
  have ha₀_pos : 1 ≤ (onionLayer H (t + 1) \ onionLayer H t).edgeSet.ncard :=
    edgeSet_sdiff_pos_of_lt (onionLayer_strictMono_le ht)
  have hb₀_pos : 1 ≤ ((onionLayer H (t + 1)).support \ (onionLayer H t).support).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (onionLayer_support_sdiff_nonempty ht)
  have hJmax_eq :
      induceMask n H (fun v ↦ U v || onionNextWmax H t U v) = onionLayer H (t + 1) := by
    ext u v
    have hUV : ∀ x : Fin n,
        (U x.1 || onionNextWmax H t U x.1) = true ↔ x ∈ (onionLayer H (t + 1)).support :=
      fun x ↦ by
        simp only [Bool.or_eq_true, onionNextWmax, x.2, ↓reduceDIte, Bool.and_eq_true,
          decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hU x]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ SimpleGraph.support_mono
            (onionLayer_mono H (Nat.le_succ t)) h1) And.left,
          fun h ↦ by
            by_cases hx : x ∈ (onionLayer H t).support
            · exact Or.inl hx
            · exact Or.inr ⟨by convert h, hx⟩⟩
    simp only [induceMask_adj, hUV u, hUV v]
    exact ⟨fun ⟨h, hu, hv⟩ ↦ onionLayer_isInduced H (t + 1) (by omega) u v h hu hv,
      fun h ↦ ⟨onionLayer_le H (t + 1) h, ⟨v, h⟩, ⟨u, h.symm⟩⟩⟩
  have he_max : pqEdgeIn n (adjH n H) U (onionNextWmax H t U) =
      (onionLayer H (t + 1) \ onionLayer H t).edgeSet.ncard := by
    rw [← edgeSet_ncard_induceMask_sdiff, hT_ind, hJmax_eq]
  have hv_max : pqMaskCard n U (onionNextWmax H t U) =
      ((onionLayer H (t + 1)).support \ (onionLayer H t).support).ncard := by
    rw [pqMaskCard_eq_ncard U (onionNextWmax H t U) (fun v hv hw ↦ by
      simp only [onionNextWmax, hv, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true'] at hw
      exact hw.2)]
    congr 1; ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, onionNextWmax, x.2, ↓reduceDIte,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hU x]
  generalize ha₀_def :
      (onionLayer H (t + 1) \ onionLayer H t).edgeSet.ncard = a₀ at ha₀_pos he_max ⊢
  generalize hb₀_def :
      ((onionLayer H (t + 1)).support \ (onionLayer H t).support).ncard = b₀ at hb₀_pos hv_max ⊢
  have hspec := pqOptW_spec (adjH n H) U (a := a) hb
  dsimp only at hspec
  have hsuppJ : ∀ v : Fin n, pqOptW n (adjH n H) U a b v.1 = true →
      v ∈ (induceMask n H (fun x ↦ U x || pqOptW n (adjH n H) U a b x)).support :=
    optW_mem_support H U ha hb
  generalize hW_def : pqOptW n (adjH n H) U a b = W at hspec hsuppJ ⊢
  let J := induceMask n H (fun v ↦ U v || W v)
  have hTJ : onionLayer H t ≤ J := hT_ind ▸ induceMask_le_union n H U W
  have hJH : J ≤ H := induceMask_le n H _
  have hsupp_eq : (J.support \ (onionLayer H t).support).ncard = pqMaskCard n U W := by
    rw [pqMaskCard_eq_ncard U W (fun v _ hw ↦ (hspec.1 v hw).2)]
    congr 1; ext v; simp only [Set.mem_sdiff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, _, hvx, _⟩, hvT⟩
      have hnv : U v.1 = false := by
        by_contra h; exact hvT ((hU v).mp (Bool.eq_true_of_not_eq_false h))
      simpa [hnv] using hvx
    · intro hv; exact ⟨hsuppJ v hv, fun hvT ↦ by
        have := (hspec.1 v.1 hv).2; rw [(hU v).mpr hvT] at this; exact absurd this (by decide)⟩
  have hedge_eq : (J \ onionLayer H t).edgeSet.ncard = pqEdgeIn n (adjH n H) U W := by
    rw [← hT_ind]; exact edgeSet_ncard_induceMask_sdiff n H U W
  have hle_max : ∀ _ : 0 < pqMaskCard n U W,
      pqEdgeIn n (adjH n H) U W * b₀ ≤ a₀ * pqMaskCard n U W := fun hv_pos ↦ by
    have h0e : 0 < pqEdgeIn n (adjH n H) U W := by
      have h0 := hspec.2.1 (fun _ ↦ false)
      have he0 : pqEdgeIn n (adjH n H) U (fun _ ↦ false) = 0 := by
        rw [← edgeSet_ncard_induceMask_sdiff]; simp
      have hv0 : pqMaskCard n U (fun _ ↦ false) = 0 := by simp [pqMaskCard_def]
      rw [he0, hv0, mul_zero, mul_zero, add_zero, zero_add] at h0
      by_contra hez; simp only [not_lt, Nat.le_zero] at hez; rw [hez, mul_zero] at h0
      have : pqMaskCard n U W = 0 := by
        rcases Nat.eq_zero_or_pos (pqMaskCard n U W) with h | h
        · exact h
        · exfalso; have := Nat.mul_pos ha h; omega
      omega
    have hTJ_lt : onionLayer H t < J := lt_of_le_of_ne hTJ fun heq ↦ by
      rw [← heq, sdiff_self, SimpleGraph.edgeSet_bot, Set.ncard_empty] at hedge_eq; omega
    have hrho := hmax.1.2.2 J hTJ_lt hJH
    rw [rhoCut_def, rhoCut_def, hedge_eq, hsupp_eq, ha₀_def, hb₀_def] at hrho
    have hmul : ((pqEdgeIn n (adjH n H) U W : ℝ≥0∞) / (pqMaskCard n U W : ℝ≥0∞)) *
          ((pqMaskCard n U W : ℝ≥0∞) * (b₀ : ℝ≥0∞)) ≤
        ((a₀ : ℝ≥0∞) / (b₀ : ℝ≥0∞)) * ((pqMaskCard n U W : ℝ≥0∞) * (b₀ : ℝ≥0∞)) :=
      mul_le_mul' hrho le_rfl
    have hl : ((pqEdgeIn n (adjH n H) U W : ℝ≥0∞) / (pqMaskCard n U W : ℝ≥0∞)) *
          ((pqMaskCard n U W : ℝ≥0∞) * (b₀ : ℝ≥0∞)) =
        (pqEdgeIn n (adjH n H) U W : ℝ≥0∞) * (b₀ : ℝ≥0∞) := by
      rw [← mul_assoc, ENNReal.div_mul_cancel (by exact_mod_cast hv_pos.ne')
        (ENNReal.natCast_ne_top _)]
    have hr : ((a₀ : ℝ≥0∞) / (b₀ : ℝ≥0∞)) * ((pqMaskCard n U W : ℝ≥0∞) * (b₀ : ℝ≥0∞)) =
        (a₀ : ℝ≥0∞) * (pqMaskCard n U W : ℝ≥0∞) := by
      rw [mul_comm (pqMaskCard n U W : ℝ≥0∞) (b₀ : ℝ≥0∞), ← mul_assoc,
        ENNReal.div_mul_cancel (by exact_mod_cast Nat.ne_of_gt hb₀_pos)
          (ENNReal.natCast_ne_top _)]
    rw [hl, hr] at hmul; exact_mod_cast hmul
  constructor
  · intro hany
    simp only [List.any_eq_true, List.mem_range] at hany
    obtain ⟨v0, hv0, hWv0⟩ := hany
    have hv_pos : 0 < pqMaskCard n U W := by
      rw [pqMaskCard_eq_ncard U W (fun v _ hw ↦ (hspec.1 v hw).2), Set.ncard_pos (Set.toFinite _)]
      exact ⟨⟨v0, hv0⟩, hWv0⟩
    have h0 := hspec.2.1 (fun _ ↦ false)
    have he0 : pqEdgeIn n (adjH n H) U (fun _ ↦ false) = 0 := by
      rw [← edgeSet_ncard_induceMask_sdiff]; simp
    have hv0' : pqMaskCard n U (fun _ ↦ false) = 0 := by simp [pqMaskCard_def]
    rw [he0, hv0', mul_zero, mul_zero, add_zero, zero_add] at h0
    have hm := hle_max hv_pos
    have hcomb : (a * b₀) * pqMaskCard n U W ≤ (a₀ * b) * pqMaskCard n U W := by
      calc (a * b₀) * pqMaskCard n U W = (a * pqMaskCard n U W) * b₀ := by ring
        _ ≤ (b * pqEdgeIn n (adjH n H) U W) * b₀ := Nat.mul_le_mul_right b₀ h0
        _ = b * (pqEdgeIn n (adjH n H) U W * b₀) := by ring
        _ ≤ b * (a₀ * pqMaskCard n U W) := Nat.mul_le_mul_left b hm
        _ = (a₀ * b) * pqMaskCard n U W := by ring
    exact Nat.le_of_mul_le_mul_right hcomb hv_pos
  · intro heq_ab
    have hle_w := hspec.2.1 (onionNextWmax H t U)
    rw [he_max, hv_max] at hle_w
    have hb_le_a : b * pqEdgeIn n (adjH n H) U W ≤ a * pqMaskCard n U W := by
      by_cases hvz : 0 < pqMaskCard n U W
      · have hm := hle_max hvz
        have hc : (b * pqEdgeIn n (adjH n H) U W) * b₀ ≤ (a * pqMaskCard n U W) * b₀ := by
          calc (b * pqEdgeIn n (adjH n H) U W) * b₀
              = b * (pqEdgeIn n (adjH n H) U W * b₀) := by ring
            _ ≤ b * (a₀ * pqMaskCard n U W) := Nat.mul_le_mul_left b hm
            _ = (a₀ * b) * pqMaskCard n U W := by ring
            _ = (a * b₀) * pqMaskCard n U W := by rw [← heq_ab]
            _ = (a * pqMaskCard n U W) * b₀ := by ring
        exact Nat.le_of_mul_le_mul_right hc hb₀_pos
      · have hv0_eq : pqMaskCard n U W = 0 := by omega
        have hemp : J.support \ (onionLayer H t).support = ∅ :=
          (Set.ncard_eq_zero (s := J.support \ (onionLayer H t).support) (Set.toFinite _)).mp
            (hsupp_eq.trans hv0_eq)
        have hJT : J ≤ onionLayer H t := fun x y hxy ↦ by
          have hxT : x ∈ (onionLayer H t).support := by
            by_contra hx; exact Set.notMem_empty x (hemp ▸ ⟨⟨y, hxy⟩, hx⟩)
          have hyT : y ∈ (onionLayer H t).support := by
            by_contra hy; exact Set.notMem_empty y (hemp ▸ ⟨⟨x, hxy.symm⟩, hy⟩)
          rw [← hT_ind]
          exact ⟨hJH hxy, (hU x).mpr hxT, (hU y).mpr hyT⟩
        have he0_eq : pqEdgeIn n (adjH n H) U W = 0 := by
          rw [← hedge_eq, le_antisymm hJT hTJ, sdiff_self, SimpleGraph.edgeSet_bot, Set.ncard_empty]
        rw [he0_eq, hv0_eq, mul_zero, mul_zero]
    have hmax_sub : ∀ v < n, onionNextWmax H t U v = true → W v = true := fun v hv hmv ↦ by
      refine hspec.2.2 (onionNextWmax H t U) ?_ v hv ?_ hmv
      · rw [he_max, hv_max]
        have : b * a₀ = a * b₀ := by rw [mul_comm b a₀, heq_ab]
        omega
      · simp only [onionNextWmax, hv, ↓reduceDIte, Bool.and_eq_true, Bool.not_eq_true'] at hmv
        exact hmv.2
    have hv_pos : 0 < pqMaskCard n U W := by
      rw [pqMaskCard_eq_ncard U W (fun v _ hw ↦ (hspec.1 v hw).2), Set.ncard_pos (Set.toFinite _)]
      obtain ⟨v0, hv0⟩ := onionLayer_support_sdiff_nonempty ht
      refine ⟨v0, hmax_sub v0.1 v0.2 ?_⟩
      simp only [onionNextWmax, v0.2, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hU v0]
      exact ⟨by simpa using hv0.1, hv0.2⟩
    have hm := hle_max hv_pos
    have hav : a * pqMaskCard n U W ≤ b * pqEdgeIn n (adjH n H) U W := by
      have : b * a₀ = a * b₀ := by rw [mul_comm b a₀, heq_ab]
      omega
    have hmul_eq : pqEdgeIn n (adjH n H) U W * b₀ = a₀ * pqMaskCard n U W := by
      refine le_antisymm hm ?_
      have hc : (a₀ * pqMaskCard n U W) * b ≤ (pqEdgeIn n (adjH n H) U W * b₀) * b := by
        calc (a₀ * pqMaskCard n U W) * b = (a₀ * b) * pqMaskCard n U W := by ring
          _ = (a * b₀) * pqMaskCard n U W := by rw [← heq_ab]
          _ = (a * pqMaskCard n U W) * b₀ := by ring
          _ ≤ (b * pqEdgeIn n (adjH n H) U W) * b₀ := Nat.mul_le_mul_right b₀ hav
          _ = (pqEdgeIn n (adjH n H) U W * b₀) * b := by ring
      rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · rw [mul_zero] at heq_ab
        have : b₀ = 0 := by
          rcases Nat.mul_eq_zero.mp heq_ab with h | h <;> [omega; exact h]
        omega
      · exact Nat.le_of_mul_le_mul_right hc hb_pos
    have hTJ_lt : onionLayer H t < J := by
      refine lt_of_le_of_ne hTJ fun heq ↦ ?_
      rw [← heq, sdiff_self, SimpleGraph.edgeSet_bot, Set.ncard_empty] at hedge_eq
      rw [← hedge_eq, zero_mul] at hmul_eq
      have : a₀ = 0 ∨ pqMaskCard n U W = 0 := Nat.mul_eq_zero.mp hmul_eq.symm
      rcases this with h | h <;> omega
    have hJ_isMax : IsRhoMaximizer H (onionLayer H t) J := by
      refine ⟨hTJ_lt, hJH, fun J' hTJ' hJ'H ↦ (hmax.1.2.2 J' hTJ' hJ'H).trans_eq ?_⟩
      rw [rhoCut_def, rhoCut_def, hedge_eq, hsupp_eq, ha₀_def, hb₀_def]
      have hb0_ne : (b₀ : ℝ≥0∞) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb₀_pos
      have hv_ne : (pqMaskCard n U W : ℝ≥0∞) ≠ 0 := by exact_mod_cast hv_pos.ne'
      have hm_cast : (a₀ : ℝ≥0∞) * (pqMaskCard n U W : ℝ≥0∞) =
          (pqEdgeIn n (adjH n H) U W : ℝ≥0∞) * (b₀ : ℝ≥0∞) := by exact_mod_cast hmul_eq.symm
      calc (a₀ : ℝ≥0∞) / (b₀ : ℝ≥0∞)
          = ((a₀ : ℝ≥0∞) * (pqMaskCard n U W : ℝ≥0∞)) /
              ((b₀ : ℝ≥0∞) * (pqMaskCard n U W : ℝ≥0∞)) :=
            (ENNReal.mul_div_mul_right _ _ hv_ne (ENNReal.natCast_ne_top _)).symm
        _ = ((b₀ : ℝ≥0∞) * (pqEdgeIn n (adjH n H) U W : ℝ≥0∞)) /
              ((b₀ : ℝ≥0∞) * (pqMaskCard n U W : ℝ≥0∞)) := by
            rw [hm_cast, mul_comm]
        _ = (pqEdgeIn n (adjH n H) U W : ℝ≥0∞) / (pqMaskCard n U W : ℝ≥0∞) :=
            ENNReal.mul_div_mul_left _ _ hb0_ne (ENNReal.natCast_ne_top _)
    have hJ_le_max : J ≤ onionLayer H (t + 1) := hmax.2 J hJ_isMax
    ext v; by_cases hv : v < n
    · refine Bool.eq_iff_iff.mpr ⟨fun hw ↦ ?_, fun hm ↦ hmax_sub v hv hm⟩
      have hsupp_v := SimpleGraph.support_mono hJ_le_max (hsuppJ ⟨v, hv⟩ hw)
      simp only [onionNextWmax, hv, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true']
      exact ⟨by simpa using hsupp_v, (hspec.1 v hw).2⟩
    · have h1 : W v = false := Bool.eq_false_of_not_eq_true fun h ↦ hv (hspec.1 v h).1
      have h2 : onionNextWmax H t U v = false := by simp [onionNextWmax, hv]
      rw [h1, h2]

lemma pqBestW_spec {n : ℕ} (H : SimpleGraph (Fin n)) {t : ℕ} (ht : t < onionLength H)
    {U : ℕ → Bool} (hU : ∀ v : Fin n, U v.1 = true ↔ v ∈ (onionLayer H t).support) :
    let W := pqBestW n (adjH n H) U
    (∀ v, W v = true → v < n ∧ U v = false) ∧
    induceMask n H (fun v ↦ U v || W v) = onionLayer H (t + 1) ∧
    (∀ v : Fin n, (U v.1 || W v.1) = true ↔ v ∈ (onionLayer H (t + 1)).support) := by
  have ha₀_pos : 1 ≤ (onionLayer H (t + 1) \ onionLayer H t).edgeSet.ncard :=
    edgeSet_sdiff_pos_of_lt (onionLayer_strictMono_le ht)
  have ha₀_le : (onionLayer H (t + 1) \ onionLayer H t).edgeSet.ncard ≤ n * n :=
    (Set.ncard_le_ncard (SimpleGraph.edgeSet_mono (sdiff_le.trans
      (onionLayer_le H (t + 1)))) (Set.toFinite _)).trans (edgeSet_ncard_le_sq H)
  have hb₀_pos : 1 ≤ ((onionLayer H (t + 1)).support \ (onionLayer H t).support).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (onionLayer_support_sdiff_nonempty ht)
  have hb₀_le : ((onionLayer H (t + 1)).support \ (onionLayer H t).support).ncard ≤ n :=
    (Set.ncard_le_ncard Set.sdiff_subset (Set.toFinite _)).trans
      ((Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp))
  have hn_pos : 0 < n := by
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0; omega
  have hchar : ∀ {a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ n),
      let W := pqOptW n (adjH n H) U a b
      (((List.range n).any fun v ↦ W v) = true →
        a * ((onionLayer H (t + 1)).support \ (onionLayer H t).support).ncard ≤
          (onionLayer H (t + 1) \ onionLayer H t).edgeSet.ncard * b) ∧
      (a * ((onionLayer H (t + 1)).support \ (onionLayer H t).support).ncard =
        (onionLayer H (t + 1) \ onionLayer H t).edgeSet.ncard * b →
        W = onionNextWmax H t U) := fun ha hb ↦ pqOptW_char H ht hU ha hb
  generalize ha₀_def :
      (onionLayer H (t + 1) \ onionLayer H t).edgeSet.ncard = a₀ at ha₀_pos ha₀_le hchar
  generalize hb₀_def : ((onionLayer H (t + 1)).support \ (onionLayer H t).support).ncard = b₀
    at hb₀_pos hb₀_le hchar
  let Wmax := onionNextWmax H t U
  change ∀ {a b : ℕ}, 1 ≤ a → b ≤ n →
    let W := pqOptW n (adjH n H) U a b
    (((List.range n).any fun v ↦ W v) = true → a * b₀ ≤ a₀ * b) ∧
    (a * b₀ = a₀ * b → W = Wmax) at hchar
  have hinv : ∀ m ≤ n * n * n,
      let st := pqBestRun n (adjH n H) U m
      1 ≤ st.2.1 ∧ st.2.1 ≤ n ∧
      (st.1 = 0 ∧ st.2.1 = 1 ∧ (∀ v, st.2.2 v = false) ∨
        1 ≤ st.1 ∧ st.1 ≤ n * n ∧
        st.2.2 = pqOptW n (adjH n H) U st.1 st.2.1 ∧
        ((List.range n).any fun v ↦ st.2.2 v) = true ∧ st.1 * b₀ ≤ a₀ * st.2.1) ∧
      ∀ p < m,
        let w := pqOptW n (adjH n H) U (p / n + 1) (p % n + 1)
        ((List.range n).any fun v ↦ w v) = true →
        (p / n + 1) * st.2.1 ≤ st.1 * (p % n + 1) := by
    intro m hm; induction m with
    | zero =>
      refine ⟨le_rfl, hn_pos, Or.inl ⟨rfl, rfl, fun _ ↦ rfl⟩,
        fun _ hp ↦ absurd hp (Nat.not_lt_zero _)⟩
    | succ m ih =>
      obtain ⟨hb1, hbn, hst, hdom⟩ := ih (by omega)
      dsimp only [pqBestRun, pqBestStep]
      generalize hst_def : pqBestRun n (adjH n H) U m = st at hb1 hbn hst hdom ⊢
      let a := m / n + 1; let b := m % n + 1
      have ha1 : 1 ≤ a := Nat.le_add_left 1 (m / n)
      have han : a ≤ n * n := by
        have hmn : m < n * (n * n) := by
          calc m < n * n * n := by omega
            _ = n * (n * n) := mul_assoc n n n
        have : m / n < n * n := Nat.div_lt_of_lt_mul hmn
        omega
      have hbn' : b ≤ n := by have := Nat.mod_lt m hn_pos; omega
      by_cases hcond : (((List.range n).any fun v ↦ pqOptW n (adjH n H) U a b v) &&
          decide (st.1 * b < a * st.2.1)) = true
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        refine ⟨Nat.le_add_left 1 (m % n), hbn', Or.inr ⟨ha1, han, rfl, hcond.1,
          (hchar ha1 hbn').1 hcond.1⟩, fun p hp hwp ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
        · have hd := hdom p hp hwp
          have hmul : ((p / n + 1) * b) * st.2.1 ≤ (a * (p % n + 1)) * st.2.1 := by
            calc ((p / n + 1) * b) * st.2.1 = ((p / n + 1) * st.2.1) * b := by ring
              _ ≤ (st.1 * (p % n + 1)) * b := Nat.mul_le_mul_right b hd
              _ = (st.1 * b) * (p % n + 1) := by ring
              _ ≤ (a * st.2.1) * (p % n + 1) := Nat.mul_le_mul_right _ hcond.2.le
              _ = (a * (p % n + 1)) * st.2.1 := by ring
          exact Nat.le_of_mul_le_mul_right hmul hb1
        · exact le_rfl
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
        refine ⟨hb1, hbn, hst, fun p hp hwp ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hp | rfl
        · exact hdom p hp hwp
        · dsimp only [a, b] at hcond
          rw [hwp, Bool.true_and, decide_eq_true_eq, not_lt] at hcond
          exact hcond
  obtain ⟨hb1, hbn, hst, hdom⟩ := hinv (n * n * n) le_rfl
  let p₀ := (a₀ - 1) * n + (b₀ - 1)
  have hp₀_lt : p₀ < n * n * n := by
    calc (a₀ - 1) * n + (b₀ - 1) < (a₀ - 1) * n + n := by omega
      _ = (a₀ - 1 + 1) * n := by ring
      _ = a₀ * n := by rw [Nat.sub_add_cancel ha₀_pos]
      _ ≤ (n * n) * n := Nat.mul_le_mul_right n ha₀_le
      _ = n * n * n := rfl
  have hp₀_a : p₀ / n + 1 = a₀ := by
    dsimp only [p₀]
    rw [add_comm ((a₀ - 1) * n), Nat.add_mul_div_right _ _ hn_pos,
      Nat.div_eq_of_lt (by omega), zero_add]
    omega
  have hp₀_b : p₀ % n + 1 = b₀ := by
    dsimp only [p₀]
    rw [add_comm ((a₀ - 1) * n), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have hW₀_eq : pqOptW n (adjH n H) U (p₀ / n + 1) (p₀ % n + 1) = Wmax := by
    rw [hp₀_a, hp₀_b]; exact (hchar ha₀_pos hb₀_le).2 rfl
  have hany₀ : ((List.range n).any fun v ↦
      pqOptW n (adjH n H) U (p₀ / n + 1) (p₀ % n + 1) v) = true := by
    rw [hW₀_eq, List.any_eq_true]
    obtain ⟨v0, hv0⟩ := onionLayer_support_sdiff_nonempty ht
    refine ⟨v0.1, List.mem_range.mpr v0.2, ?_⟩
    simp only [Wmax, onionNextWmax, v0.2, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hU v0]
    exact ⟨by simpa using hv0.1, hv0.2⟩
  have hdom₀ := hdom p₀ hp₀_lt hany₀
  rw [hp₀_a, hp₀_b] at hdom₀
  generalize hst_end : pqBestRun n (adjH n H) U (n * n * n) = st at hb1 hbn hst hdom₀
  rcases hst with ⟨h0, _, _⟩ | ⟨ha1, _, hWst, _, hle₀⟩
  · rw [h0, zero_mul] at hdom₀
    have : a₀ * st.2.1 = 0 := by omega
    rcases Nat.mul_eq_zero.mp this with h | h <;> omega
  · have heq_ab : st.1 * b₀ = a₀ * st.2.1 := le_antisymm hle₀ hdom₀
    have hW_eq : pqBestW n (adjH n H) U = Wmax := by
      dsimp only [pqBestW]; rw [hst_end, hWst]; exact (hchar ha1 hbn).2 heq_ab
    have hUV : ∀ v : Fin n,
        (U v.1 || pqBestW n (adjH n H) U v.1) = true ↔ v ∈ (onionLayer H (t + 1)).support :=
      fun v ↦ by
        rw [hW_eq]
        simp only [Wmax, onionNextWmax, v.2, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hU v]
        exact ⟨fun h ↦ h.elim (fun h1 ↦ SimpleGraph.support_mono
            (onionLayer_mono H (Nat.le_succ t)) h1) And.left,
          fun h ↦ by
            by_cases hvT : v ∈ (onionLayer H t).support
            · exact Or.inl hvT
            · exact Or.inr ⟨by convert h, hvT⟩⟩
    refine ⟨fun v hv ↦ ?_, ?_, hUV⟩
    · rw [hW_eq] at hv; by_cases hvn : v < n
      · simp only [Wmax, onionNextWmax, hvn, ↓reduceDIte, Bool.and_eq_true,
          Bool.not_eq_true'] at hv
        exact ⟨hvn, hv.2⟩
      · simp [Wmax, onionNextWmax, hvn] at hv
    · ext u v; simp only [induceMask_adj, hUV u, hUV v]
      exact ⟨fun ⟨h, hu, hv⟩ ↦ onionLayer_isInduced H (t + 1) (by omega) u v h hu hv,
        fun h ↦ ⟨onionLayer_le H (t + 1) h, ⟨v, h⟩, ⟨u, h.symm⟩⟩⟩

/-- One onion-peeling mask update `U ↦ U ∪ pqBestW n adj U`. -/
def onionMaskStep (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) (v : ℕ) : Bool :=
  U v || pqBestW n adj U v

lemma onionMaskStep_def (n : ℕ) (adj : ℕ → ℕ → Bool) (U : ℕ → Bool) (v : ℕ) :
    onionMaskStep n adj U v = (U v || pqBestW n adj U v) := rfl

/-- `t`-th onion-layer vertex-support indicator mask. -/
def onionMaskSeq (n : ℕ) (adj : ℕ → ℕ → Bool) (t : ℕ) : ℕ → Bool :=
  (onionMaskStep n adj)^[t] (fun _ ↦ false)

lemma onionMaskSeq_def (n : ℕ) (adj : ℕ → ℕ → Bool) (t : ℕ) :
    onionMaskSeq n adj t = (onionMaskStep n adj)^[t] (fun _ ↦ false) := rfl

lemma onionLength_le_n {n : ℕ} (H : SimpleGraph (Fin n)) : onionLength H ≤ n := by
  have hinc : ∀ t ≤ onionLength H, t ≤ (onionLayer H t).support.ncard := fun t ht ↦ by
    induction t with
    | zero => simp
    | succ t ih =>
      have hsub : (onionLayer H t).support ⊂ (onionLayer H (t + 1)).support :=
        ssubset_iff_subset_ne.mpr
          ⟨SimpleGraph.support_mono (onionLayer_mono H (Nat.le_succ t)), fun heq ↦ by
            obtain ⟨v, hv⟩ := onionLayer_support_sdiff_nonempty (by omega : t < onionLength H)
            exact hv.2 (heq ▸ hv.1)⟩
      have hlt : (onionLayer H t).support.ncard < (onionLayer H (t + 1)).support.ncard :=
        Set.ncard_lt_ncard hsub (Set.toFinite _)
      have := ih (by omega); omega
  have hle : (onionLayer H (onionLength H)).support.ncard ≤ n :=
    (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans (by simp)
  exact (hinc (onionLength H) le_rfl).trans hle

lemma onionMaskSeq_spec {n : ℕ} (H : SimpleGraph (Fin n)) :
    (∀ t ≤ onionLength H,
      induceMask n H (onionMaskSeq n (adjH n H) t) = onionLayer H t ∧
      (∀ v : Fin n, onionMaskSeq n (adjH n H) t v.1 = true ↔ v ∈ (onionLayer H t).support)) ∧
    (∀ t, onionLength H ≤ t →
      onionMaskSeq n (adjH n H) t = onionMaskSeq n (adjH n H) (onionLength H)) := by
  have hpre : ∀ t ≤ onionLength H,
      induceMask n H (onionMaskSeq n (adjH n H) t) = onionLayer H t ∧
      (∀ v : Fin n, onionMaskSeq n (adjH n H) t v.1 = true ↔ v ∈ (onionLayer H t).support) := by
    intro t ht; induction t with
    | zero =>
      refine ⟨by ext; simp [onionMaskSeq], fun v ↦ by simp [onionMaskSeq]⟩
    | succ t ih =>
      obtain ⟨_, ihU⟩ := ih (by omega)
      have hstep := pqBestW_spec H (by omega : t < onionLength H) ihU
      have heq : onionMaskSeq n (adjH n H) (t + 1) = fun v ↦
          onionMaskSeq n (adjH n H) t v ||
            pqBestW n (adjH n H) (onionMaskSeq n (adjH n H) t) v := by
        dsimp only [onionMaskSeq]; rw [Function.iterate_succ_apply']; rfl
      rw [heq]; exact ⟨hstep.2.1, hstep.2.2⟩
  have hfix : onionMaskStep n (adjH n H) (onionMaskSeq n (adjH n H) (onionLength H)) =
      onionMaskSeq n (adjH n H) (onionLength H) := by
    let U := onionMaskSeq n (adjH n H) (onionLength H)
    obtain ⟨_, hUM⟩ := hpre (onionLength H) le_rfl
    have hvalid0 : ∀ k, pqEdgeValid n (adjH n H) U k = false := by
      intro k; by_cases hk : k < n * n
      · have hn : 0 < n := by
          by_contra h0; have hn0 : n = 0 := by omega
          subst hn0; omega
        have h1 := Nat.div_lt_of_lt_mul hk; have h2 := Nat.mod_lt k hn
        rw [pqEdgeValid_def]
        by_cases hadj : H.Adj ⟨k / n, h1⟩ ⟨k % n, h2⟩
        · have hu1 : U (k / n) = true :=
            (hUM ⟨k / n, h1⟩).mpr (by rw [onionLayer_onionLength]; exact ⟨⟨k % n, h2⟩, hadj⟩)
          have hu2 : U (k % n) = true :=
            (hUM ⟨k % n, h2⟩).mpr (by rw [onionLayer_onionLength]; exact ⟨⟨k / n, h1⟩, hadj.symm⟩)
          simp [hu1, hu2]
        · simp [adjH_def, h1, h2, hadj]
      · simp [pqEdgeValid_def, hk]
    have hopt0 : ∀ a b, 1 ≤ a → b ≤ n → pqOptW n (adjH n H) U a b = fun _ ↦ false :=
      fun a b ha hb ↦ by
        have hspec := pqOptW_spec (adjH n H) U (a := a) hb
        have h0 := hspec.2.1 (fun _ ↦ false)
        have hedge0 : ∀ W, pqEdgeIn n (adjH n H) U W = 0 := fun W ↦ by
          simp [pqEdgeIn_def, hvalid0]
        rw [hedge0, hedge0, mul_zero, zero_add, zero_add] at h0
        have hv0 : pqMaskCard n U (fun _ ↦ false) = 0 := by simp [pqMaskCard_def]
        rw [hv0, mul_zero] at h0
        have hm0 : pqMaskCard n U (pqOptW n (adjH n H) U a b) = 0 := by nlinarith
        ext v; by_cases hv : v < n
        · by_contra hne
          have ht : pqOptW n (adjH n H) U a b v = true := Bool.eq_true_of_not_eq_false hne
          have hpos : 0 < pqMaskCard n U (pqOptW n (adjH n H) U a b) := by
            rw [pqMaskCard_eq_ncard _ _ (fun x _ hx ↦ (hspec.1 x hx).2),
              Set.ncard_pos (Set.toFinite _)]
            exact ⟨⟨v, hv⟩, ht⟩
          omega
        · exact Bool.eq_false_of_not_eq_true fun h ↦ hv (hspec.1 v h).1
    have hbest : pqBestW n (adjH n H) U = fun _ ↦ false := by
      by_cases hn : n = 0
      · subst hn; rfl
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        have hrun : ∀ m, pqBestRun n (adjH n H) U m = (0, 1, fun _ ↦ false) := fun m ↦ by
          induction m with
          | zero => rfl
          | succ m ih =>
            change pqBestStep n (adjH n H) U m (pqBestRun n (adjH n H) U m) = _
            rw [ih]; dsimp only [pqBestStep]
            rw [hopt0 (m / n + 1) (m % n + 1) (Nat.le_add_left 1 (m / n))
              (by have := Nat.mod_lt m hn_pos; omega)]
            simp
        exact congrArg (fun x : ℕ × ℕ × (ℕ → Bool) ↦ x.2.2) (hrun (n * n * n))
    funext v; dsimp only [onionMaskStep]; rw [hbest, Bool.or_false]
  exact ⟨hpre, fun t ht ↦ by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    induction d with
    | zero => rfl
    | succ d ih =>
      have hsucc : onionMaskSeq n (adjH n H) (onionLength H + d + 1) =
          onionMaskStep n (adjH n H) (onionMaskSeq n (adjH n H) (onionLength H + d)) := by
        dsimp only [onionMaskSeq]; rw [Function.iterate_succ_apply']
      rw [← add_assoc, hsucc, ih (by omega), hfix]⟩

end OnionSequence

end Papers.arxiv_2503_15723
