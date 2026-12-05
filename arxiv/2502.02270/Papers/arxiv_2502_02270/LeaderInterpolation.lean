module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Alcalde, Giovanni Fantuzzi, Enrique
   Zuazua, "Exact Sequence Interpolation with Transformers", arXiv:2502.02270 (v4),
   https://arxiv.org/abs/2502.02270v4, DOI: https://doi.org/10.1007/s44439-026-00005-y. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02270.Architecture
public import Papers.arxiv_2502_02270.Asymptotics
public import Papers.arxiv_2502_02270.StructuralLemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma

/-!
# Leader Selection, Hardmax Collapse, and Exact Output Interpolation

This module formalizes, under standard Lean axioms, the leader target geometry, feed-forward
leader-placement chain, single-block hardmax collapse, and exact output interpolation transformer
from Sections 5.3, 5.4, 5.5, and 6.2 of Albert Alcalde, Giovanni Fantuzzi, and Enrique Zuazua,
*Exact Sequence Interpolation with Transformers* (`arXiv:2502.02270v4`).

## Main declarations

* `leaderIndexSet`, `leaderPlacedSeq`, `exists_shift_mem_closedHypercube`: the subset
  `{0, ..., m - 1}` of leader token indices in `Fin n`, sequences with shifted non-leader tokens
  and placed leader tokens, and uniform translation of finite token families into a positive
  closed hypercube $[a_1, a_2]^d \subset \mathbb{R}_{>0}^d$.
* `negSpherePoint`, `exists_delta_separated_leader_targets`: explicit points on
  $S_R \cap \mathbb{R}_{<0}^d$ in dimension $d \ge 2$ and existence of $\delta$-projection-separated
  primary and secondary leader targets along a unit direction $w \in \mathbb{R}_{<0}^d$.
* `evalFFChain`, `ffChainToIdTransformer`, `ffChainWithLastSA`,
  `exists_leader_placement_ff_chain`: sequential feed-forward chains, transformer block wrappers,
  and width-4 feed-forward leader placement of depth $1 + \sum_j m_j$.
* `hardmaxCollapseBlock`, `isLowRankOrScalar_hardmaxCollapseBlock`,
  `evalHardmax_hardmaxCollapseBlock_leaderPlacedSeq`,
  `range_evalHardmax_hardmaxCollapseBlock_leaderPlacedSeq`: the single-block hardmax collapse
  architecture $(\mathrm{FF}_{\mathrm{id}}, (0, I_d, I_d))$ collapsing each leader-placed sequence
  onto `Set.range (pLead j)`.
* `exists_interpolation_transformer`: width-4 feed-forward transformer with identity
  self-attention of depth $\sum_j m_j$ mapping collapsed sequences onto target token sets under
  both hardmax and softmax evaluation.

## Source correspondence

* Section 5.3: `leaderIndexSet`, `mem_leaderIndexSet_iff`,
  `card_leaderIndexSet`, `leaderPlacedSeq`, `exists_shift_mem_closedHypercube`, `evalFFChain`,
  `ffChainToIdTransformer`, `ffChainWithLastSA`, `exists_leader_placement_ff_chain`.
* Section 5.3 & Section 6.2: `negSpherePoint`,
  `negSpherePoint_mem_hypersphere_inter_negOrthant`, `injOn_negSpherePoint`,
  `exists_delta_separated_leader_targets`.
* Section 5.4: `hardmaxCollapseBlock`,
  `isLowRankOrScalar_hardmaxCollapseBlock`, `hardmaxCluster_leaderPlacedSeq`,
  `evalHardmax_hardmaxCollapseBlock_leaderPlacedSeq`,
  `range_evalHardmax_hardmaxCollapseBlock_leaderPlacedSeq`.
* Section 5.5: `exists_interpolation_transformer`.

## Formalization notes

None.
-/

public section

open scoped RealInnerProductSpace Matrix BigOperators

namespace Papers.arxiv_2502_02270

/-! ### Section 5.3: Leader Index Sets, Bounding Hypercubes, and Leader-Placed Sequences -/

/-- The subset `{0, ..., m - 1}` of leader indices in `Fin n`. -/
def leaderIndexSet (m n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val < m

/-- Definitional unfolding of `leaderIndexSet`. -/
theorem leaderIndexSet_def (m n : ℕ) :
    leaderIndexSet m n = Finset.univ.filter fun i : Fin n ↦ i.val < m := by
  unfold leaderIndexSet; rfl

/-- Membership characterization for `leaderIndexSet m n`. -/
@[simp] theorem mem_leaderIndexSet_iff {m n : ℕ} {i : Fin n} :
    i ∈ leaderIndexSet m n ↔ i.val < m := by simp [leaderIndexSet]

/-- When `m ≤ n`, the leader index set `leaderIndexSet m n` has cardinality `m`. -/
theorem card_leaderIndexSet {m n : ℕ} (hmn : m ≤ n) :
    (leaderIndexSet m n).card = m := by
  have heq : leaderIndexSet m n =
      Finset.univ.map ⟨fun k : Fin m ↦ ⟨k.val, Nat.lt_of_lt_of_le k.isLt hmn⟩,
        fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext i
    simp only [mem_leaderIndexSet_iff, Finset.mem_map, Finset.mem_univ, true_and]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.isLt⟩
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Sequence obtained after shifting by `u` and placing the first `m` tokens at `pLead`. -/
noncomputable def leaderPlacedSeq {d m n : ℕ} (X : TokenSeq d n) (u : Token d)
    (pLead : Fin m → Token d) : TokenSeq d n :=
  fun i ↦ if hi : i.val < m then pLead ⟨i.val, hi⟩ else X i + u

/-- Definitional unfolding of `leaderPlacedSeq`. -/
theorem leaderPlacedSeq_def {d m n : ℕ} (X : TokenSeq d n) (u : Token d)
    (pLead : Fin m → Token d) :
    leaderPlacedSeq X u pLead =
      fun i ↦ if hi : i.val < m then pLead ⟨i.val, hi⟩ else X i + u := by
  unfold leaderPlacedSeq; rfl

/-- At a leader index `i.val < m`, `leaderPlacedSeq` evaluates to `pLead ⟨i.val, hi⟩`. -/
@[simp] theorem leaderPlacedSeq_apply_of_lt {d m n : ℕ} (X : TokenSeq d n) (u : Token d)
    (pLead : Fin m → Token d) {i : Fin n} (hi : i.val < m) :
    leaderPlacedSeq X u pLead i = pLead ⟨i.val, hi⟩ := by
  unfold leaderPlacedSeq; simp [hi]

/-- At a non-leader index `m ≤ i.val`, `leaderPlacedSeq` evaluates to `X i + u`. -/
@[simp] theorem leaderPlacedSeq_apply_of_le {d m n : ℕ} (X : TokenSeq d n) (u : Token d)
    (pLead : Fin m → Token d) {i : Fin n} (hi : m ≤ i.val) :
    leaderPlacedSeq X u pLead i = X i + u := by
  unfold leaderPlacedSeq; simp [not_lt.mpr hi]

/-- When `m ≤ n`, the image of `leaderIndexSet m n` under `leaderPlacedSeq X u pLead` equals
`Set.range pLead`. -/
theorem image_leaderIndexSet_leaderPlacedSeq {d m n : ℕ} (hmn : m ≤ n) (X : TokenSeq d n)
    (u : Token d) (pLead : Fin m → Token d) :
    leaderPlacedSeq X u pLead '' (leaderIndexSet m n : Set (Fin n)) = Set.range pLead := by
  ext y
  simp only [Set.mem_image, Finset.mem_coe, mem_leaderIndexSet_iff, Set.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i.val, hi⟩, (leaderPlacedSeq_apply_of_lt X u pLead hi).symm⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k.val, Nat.lt_of_lt_of_le k.isLt hmn⟩, k.isLt,
      leaderPlacedSeq_apply_of_lt X u pLead k.isLt⟩

private lemma abs_ofLp_le_norm {d : ℕ} (x : Token d) (c : Fin d) :
    |x.ofLp c| ≤ ‖x‖ := by
  have hsq : (x.ofLp c) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, ← sq]
    exact Finset.single_le_sum (f := fun i : Fin d ↦ (x.ofLp i) ^ 2)
      (fun i _ ↦ sq_nonneg (x.ofLp i)) (Finset.mem_univ c)
  simpa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg x)] using Real.sqrt_le_sqrt hsq

/-- Any finite collection of token sequences can be uniformly shifted by a vector `u` into a
strictly positive closed hypercube `closedHypercube d a₁ a₂` with `0 < a₁` and `a₁ < a₂`. -/
theorem exists_shift_mem_closedHypercube {d N : ℕ} {n : Fin N → ℕ}
    (X : ∀ j : Fin N, TokenSeq d (n j)) :
    ∃ (u : Token d) (a₁ a₂ : ℝ),
      0 < a₁ ∧ a₁ < a₂ ∧
      ∀ (j : Fin N) (i : Fin (n j)), X j i + u ∈ closedHypercube d a₁ a₂ := by
  have hM_ex : ∃ M : ℝ, 1 ≤ M ∧ ∀ (j : Fin N) (i : Fin (n j)), ‖X j i‖ ≤ M - 1 := by
    refine ⟨1 + ∑ j' : Fin N, ∑ i' : Fin (n j'), ‖X j' i'‖, ?_, fun j i ↦ ?_⟩
    · have hsum : 0 ≤ ∑ j' : Fin N, ∑ i' : Fin (n j'), ‖X j' i'‖ :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    · have hle₁ : ‖X j i‖ ≤ ∑ i' : Fin (n j), ‖X j i'‖ :=
        Finset.single_le_sum (f := fun i' : Fin (n j) ↦ ‖X j i'‖)
          (fun i' _ ↦ norm_nonneg (X j i')) (Finset.mem_univ i)
      have hle₂ : ∑ i' : Fin (n j), ‖X j i'‖ ≤ ∑ j' : Fin N, ∑ i' : Fin (n j'), ‖X j' i'‖ :=
        Finset.single_le_sum (f := fun j' : Fin N ↦ ∑ i' : Fin (n j'), ‖X j' i'‖)
          (fun j' _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      linarith
  obtain ⟨M, hM, hnorm_le⟩ := hM_ex
  refine ⟨(M + 1) • onesVec d, 1, 2 * M + 1, zero_lt_one, by linarith, fun j i ↦ ?_⟩
  rw [mem_closedHypercube_iff]
  intro c
  have habs := abs_le.mp ((abs_ofLp_le_norm (X j i) c).trans (hnorm_le j i))
  have hadd : (X j i + (M + 1) • onesVec d).ofLp c = (X j i).ofLp c + (M + 1) := by
    simp [ofLp_onesVec]
  rw [hadd]
  constructor <;> linarith

/-- Primary leaders in `upperCornerSet d a₂` and secondary leaders in `negOrthant d` lie strictly
outside `closedHypercube d a₁ a₂` whenever `0 < a₁` and `[NeZero d]`. -/
theorem not_mem_closedHypercube_of_leader_targets {d m : ℕ} [NeZero d] {a₁ a₂ R : ℝ}
    (hm : 0 < m) (ha₁ : 0 < a₁) {pLead : Fin m → Token d}
    (hp0 : pLead ⟨0, hm⟩ ∈ upperCornerSet d a₂)
    (hpk : ∀ k : Fin m, 0 < k.val → pLead k ∈ hypersphere d R ∩ negOrthant d)
    (k : Fin m) :
    pLead k ∉ closedHypercube d a₁ a₂ := by
  intro hmem
  let c₀ : Fin d := ⟨0, NeZero.pos d⟩
  have hc₀ := (mem_closedHypercube_iff.mp hmem) c₀
  by_cases hk0 : k.val = 0
  · have hkeq : k = ⟨0, hm⟩ := Fin.ext hk0
    rw [hkeq] at hc₀
    linarith [mem_upperCornerSet_iff.mp hp0 c₀]
  · linarith [mem_negOrthant_iff.mp (hpk k (Nat.pos_of_ne_zero hk0)).2 c₀]

/-- If `X` and `pLead` are injective, all shifted tokens `X i + u` lie in
`closedHypercube d a₁ a₂`, and all `pLead k` lie outside `closedHypercube d a₁ a₂`, then
`leaderPlacedSeq X u pLead` is injective. -/
theorem injective_leaderPlacedSeq {d m n : ℕ} {a₁ a₂ : ℝ} {X : TokenSeq d n}
    (hX_inj : Function.Injective X) {u : Token d}
    (hBox : ∀ i : Fin n, X i + u ∈ closedHypercube d a₁ a₂)
    {pLead : Fin m → Token d} (hpLead_inj : Function.Injective pLead)
    (hpLead_out : ∀ k : Fin m, pLead k ∉ closedHypercube d a₁ a₂) :
    Function.Injective (leaderPlacedSeq X u pLead) := by
  intro i₁ i₂ heq
  by_cases hi₁ : i₁.val < m <;> by_cases hi₂ : i₂.val < m
  · rw [leaderPlacedSeq_apply_of_lt X u pLead hi₁,
      leaderPlacedSeq_apply_of_lt X u pLead hi₂] at heq
    have hk := hpLead_inj heq
    have hval : (⟨i₁.val, hi₁⟩ : Fin m).val = (⟨i₂.val, hi₂⟩ : Fin m).val :=
      congrArg Fin.val hk
    exact Fin.ext hval
  · rw [leaderPlacedSeq_apply_of_lt X u pLead hi₁,
      leaderPlacedSeq_apply_of_le X u pLead (not_lt.mp hi₂)] at heq
    exact False.elim (hpLead_out ⟨i₁.val, hi₁⟩ (heq ▸ hBox i₂))
  · rw [leaderPlacedSeq_apply_of_le X u pLead (not_lt.mp hi₁),
      leaderPlacedSeq_apply_of_lt X u pLead hi₂] at heq
    exact False.elim (hpLead_out ⟨i₂.val, hi₂⟩ (heq.symm ▸ hBox i₁))
  · rw [leaderPlacedSeq_apply_of_le X u pLead (not_lt.mp hi₁),
      leaderPlacedSeq_apply_of_le X u pLead (not_lt.mp hi₂)] at heq
    exact hX_inj (add_right_cancel heq)

/-! ### Sections 5.3 & 6.2: Negative-Orthant Hypersphere Points and Separated Leader Targets -/

private noncomputable def rawNegVec (d : ℕ) (s : ℝ) : Token d :=
  WithLp.toLp 2 fun c : Fin d ↦ if c.val = 1 then -s else -1

private lemma rawNegVec_ne_zero {d : ℕ} (hd : 2 ≤ d) (s : ℝ) : rawNegVec d s ≠ 0 := by
  intro h0
  have hc : (rawNegVec d s).ofLp ⟨0, by omega⟩ = 0 := by rw [h0]; rfl
  simp [rawNegVec] at hc

private lemma norm_rawNegVec_pos {d : ℕ} (hd : 2 ≤ d) (s : ℝ) : 0 < ‖rawNegVec d s‖ :=
  norm_pos_iff.mpr (rawNegVec_ne_zero hd s)

/-- Point on the negative-orthant hypersphere $S_R \cap \mathbb{R}_{<0}^d$ parameterized by
$s > 0$, obtained by scaling the vector with coordinate `1` equal to `-s` and all other coordinates
`-1` to Euclidean norm `R`. -/
noncomputable def negSpherePoint (d : ℕ) (R s : ℝ) : Token d :=
  (R / ‖rawNegVec d s‖) • rawNegVec d s

/-- Expressing `negSpherePoint d R s` as `R` times the unit vector `negSpherePoint d 1 s`. -/
theorem negSpherePoint_eq_smul (d : ℕ) (R s : ℝ) :
    negSpherePoint d R s = R • negSpherePoint d 1 s := by
  simp [negSpherePoint, div_eq_mul_inv, mul_smul]

/-- For `2 ≤ d`, `R > 0`, and `s > 0`, `negSpherePoint d R s` lies in
`hypersphere d R ∩ negOrthant d`. -/
theorem negSpherePoint_mem_hypersphere_inter_negOrthant {d : ℕ} (hd : 2 ≤ d) {R s : ℝ}
    (hR : 0 < R) (hs : 0 < s) :
    negSpherePoint d R s ∈ hypersphere d R ∩ negOrthant d := by
  have hnorm_pos := norm_rawNegVec_pos hd s
  have hscale_pos : 0 < R / ‖rawNegVec d s‖ := div_pos hR hnorm_pos
  refine ⟨?_, ?_⟩
  · rw [mem_hypersphere_iff, negSpherePoint, norm_smul, Real.norm_of_nonneg hscale_pos.le]
    exact div_mul_cancel₀ R hnorm_pos.ne'
  · rw [mem_negOrthant_iff]
    intro c
    simp only [negSpherePoint, rawNegVec, PiLp.smul_apply, smul_eq_mul]
    split_ifs
    · exact mul_neg_of_pos_of_neg hscale_pos (neg_neg_of_pos hs)
    · exact mul_neg_of_pos_of_neg hscale_pos neg_one_lt_zero

/-- For `2 ≤ d` and `R ≠ 0`, the ratio of coordinate `1` to coordinate `0` of
`negSpherePoint d R s` recovers `s`. -/
theorem negSpherePoint_coord_ratio {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : R ≠ 0) (s : ℝ) :
    (negSpherePoint d R s).ofLp ⟨1, hd⟩ /
      (negSpherePoint d R s).ofLp ⟨0, by omega⟩ = s := by
  have hscale_ne : R / ‖rawNegVec d s‖ ≠ 0 :=
    div_ne_zero hR (norm_rawNegVec_pos hd s).ne'
  have hc0 : (negSpherePoint d R s).ofLp ⟨0, by omega⟩ = -(R / ‖rawNegVec d s‖) := by
    simp [negSpherePoint, rawNegVec]
  have hc1 : (negSpherePoint d R s).ofLp ⟨1, hd⟩ = -(R / ‖rawNegVec d s‖) * s := by
    simp [negSpherePoint, rawNegVec]
  rw [hc0, hc1]
  exact mul_div_cancel_left₀ s (neg_ne_zero.mpr hscale_ne)

/-- For `2 ≤ d` and `R > 0`, `s ↦ negSpherePoint d R s` is injective on `Set.Ioi 0`. -/
theorem injOn_negSpherePoint {d : ℕ} (hd : 2 ≤ d) {R : ℝ} (hR : 0 < R) :
    Set.InjOn (negSpherePoint d R) (Set.Ioi 0) := by
  intro s₁ _ s₂ _ heq
  rw [← negSpherePoint_coord_ratio hd hR.ne' s₁, ← negSpherePoint_coord_ratio hd hR.ne' s₂, heq]

private lemma inner_pos_of_negOrthant {d : ℕ} (hd : 2 ≤ d) {x y : Token d}
    (hx : x ∈ negOrthant d) (hy : y ∈ negOrthant d) : 0 < ⟪x, y⟫ := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial]
  exact Finset.sum_pos (fun c _ ↦ mul_pos_of_neg_of_neg (mem_negOrthant_iff.mp hy c)
    (mem_negOrthant_iff.mp hx c)) hne

private lemma exists_unit_negOrthant_inner_ne_zero {d : ℕ} (hd : 2 ≤ d) {ι : Type*} [Finite ι]
    (qHat : ι → Token d) (hq_inj : Function.Injective qHat) :
    ∃ w : Token d, w ∈ negOrthant d ∧ ‖w‖ = 1 ∧
      ∀ (p₁ p₂ : ι), p₁ ≠ p₂ → ⟪w, qHat p₁ - qHat p₂⟫ ≠ 0 := by
  let DiffIdx := { pair : ι × ι // pair.1 ≠ pair.2 }
  let diffVec : DiffIdx → Token d := fun pair ↦ qHat pair.1.1 - qHat pair.1.2
  have hdiff_ne : ∀ pair : DiffIdx, diffVec pair ≠ 0 :=
    fun pair ↦ sub_ne_zero.mpr (hq_inj.ne pair.2)
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨v, hv_dist, hv_sep⟩ :=
    exists_norm_sub_lt_and_inner_ne_zero diffVec hdiff_ne (-onesVec d) hhalf
  have hv_neg : v ∈ negOrthant d := by
    rw [mem_negOrthant_iff]
    intro c
    have hcoord : |(v - (-onesVec d)).ofLp c| < 1 / 2 :=
      (abs_ofLp_le_norm (v - (-onesVec d)) c).trans_lt hv_dist
    have hc : (v - (-onesVec d)).ofLp c = v.ofLp c + 1 := by simp
    rw [hc] at hcoord
    linarith [(abs_lt.mp hcoord).2]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hc := mem_negOrthant_iff.mp hv_neg ⟨0, by omega⟩
    rw [hv0] at hc; simp at hc
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  refine ⟨‖v‖⁻¹ • v, ?_, ?_, fun p₁ p₂ hne ↦ ?_⟩
  · rw [mem_negOrthant_iff]
    intro c
    simp only [PiLp.smul_apply, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hv_pos) (mem_negOrthant_iff.mp hv_neg c)
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
      inv_mul_cancel₀ hv_pos.ne']
  · rw [real_inner_smul_left]
    exact mul_ne_zero (inv_ne_zero hv_pos.ne') (hv_sep ⟨(p₁, p₂), hne⟩)

private lemma negSpherePoint_coord_lt_neg {d : ℕ} (hd : 2 ≤ d) {R s δ CNorm : ℝ}
    (hR : 0 < R) (hs : 1 ≤ s) (hCNorm : 0 < CNorm) (hr_lt : ‖rawNegVec d s‖ < CNorm)
    (hR_ge : 2 * δ * CNorm ≤ R) (c : Fin d) :
    (negSpherePoint d R s).ofLp c < -2 * δ := by
  have hr_pos := norm_rawNegVec_pos hd s
  have hraw_ge : 1 ≤ -(rawNegVec d s).ofLp c := by
    simp only [rawNegVec]
    split_ifs <;> linarith
  have hcoord_eq : -(negSpherePoint d R s).ofLp c =
      (R / ‖rawNegVec d s‖) * (-(rawNegVec d s).ofLp c) := by
    simp only [negSpherePoint, PiLp.smul_apply, smul_eq_mul]; ring
  have hgt : 2 * δ < -(negSpherePoint d R s).ofLp c := by
    rw [hcoord_eq]
    calc 2 * δ = (2 * δ * CNorm) / CNorm := (mul_div_cancel_right₀ (2 * δ) hCNorm.ne').symm
      _ ≤ R / CNorm := div_le_div_of_nonneg_right hR_ge hCNorm.le
      _ < R / ‖rawNegVec d s‖ := div_lt_div_of_pos_left hR hr_pos hr_lt
      _ ≤ (R / ‖rawNegVec d s‖) * (-(rawNegVec d s).ofLp c) :=
        le_mul_of_one_le_right (div_pos hR hr_pos).le hraw_ge
  linarith

private lemma inner_sep_pLead {d N : ℕ} (hd : 2 ≤ d) {m : Fin N → ℕ}
    {w : Token d} (hw_neg : w ∈ negOrthant d) (hw_norm : ‖w‖ = 1)
    {R δ ζ : ℝ} (hδ : 0 < δ) (hR_pos : 0 < R) (hζ_pos : 0 < ζ) (hR_ge : 4 * δ / ζ ≤ R)
    {lamLead : Fin N → ℝ} (hlam_ge_4δ : ∀ j : Fin N, 4 * δ ≤ lamLead j)
    (hlam_sep : ∀ ⦃j₁ j₂ : Fin N⦄, j₁ < j₂ → lamLead j₂ + 4 * δ ≤ lamLead j₁)
    {qHat : ((j : Fin N) × Fin (m j)) → Token d}
    (hqHat_neg : ∀ p : (j : Fin N) × Fin (m j), qHat p ∈ negOrthant d)
    (hζ_le : ∀ p₁ p₂ : (j : Fin N) × Fin (m j), p₁ ≠ p₂ → ζ ≤ |⟪w, qHat p₁ - qHat p₂⟫|)
    {pLead : ∀ j : Fin N, Fin (m j) → Token d}
    (hp_zero : ∀ (j : Fin N) (k : Fin (m j)), k.val = 0 → pLead j k = (-lamLead j) • w)
    (hp_pos : ∀ (j : Fin N) (k : Fin (m j)), 0 < k.val → pLead j k = R • qHat ⟨j, k⟩)
    {p₁ p₂ : (j : Fin N) × Fin (m j)} (hne : p₁ ≠ p₂) :
    4 * δ ≤ |⟪w, pLead p₁.1 p₁.2 - pLead p₂.1 p₂.2⟫| := by
  rcases p₁ with ⟨j₁, k₁⟩
  rcases p₂ with ⟨j₂, k₂⟩
  dsimp only
  by_cases hk₁ : k₁.val = 0 <;> by_cases hk₂ : k₂.val = 0
  · have hj_ne : j₁ ≠ j₂ := fun hjeq ↦ by
      subst hjeq
      exact hne (congrArg (Sigma.mk j₁) (Fin.ext (hk₁.trans hk₂.symm)))
    rw [hp_zero j₁ k₁ hk₁, hp_zero j₂ k₂ hk₂, inner_sub_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hw_norm, one_pow, mul_one, mul_one]
    rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
    · rw [abs_of_neg (by linarith [hlam_sep hlt])]; linarith [hlam_sep hlt]
    · exact False.elim (hj_ne heq)
    · rw [abs_of_nonneg (by linarith [hlam_sep hgt])]; linarith [hlam_sep hgt]
  · have hRpos₂ : 0 < R * ⟪w, qHat ⟨j₂, k₂⟩⟫ :=
      mul_pos hR_pos (inner_pos_of_negOrthant hd hw_neg (hqHat_neg ⟨j₂, k₂⟩))
    rw [hp_zero j₁ k₁ hk₁, hp_pos j₂ k₂ (Nat.pos_of_ne_zero hk₂), inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw_norm,
      one_pow, mul_one]
    rw [abs_of_neg (by linarith [hlam_ge_4δ j₁])]; linarith [hlam_ge_4δ j₁]
  · have hRpos₁ : 0 < R * ⟪w, qHat ⟨j₁, k₁⟩⟫ :=
      mul_pos hR_pos (inner_pos_of_negOrthant hd hw_neg (hqHat_neg ⟨j₁, k₁⟩))
    rw [hp_pos j₁ k₁ (Nat.pos_of_ne_zero hk₁), hp_zero j₂ k₂ hk₂, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hw_norm,
      one_pow, mul_one]
    rw [abs_of_pos (by linarith [hlam_ge_4δ j₂])]; linarith [hlam_ge_4δ j₂]
  · rw [hp_pos j₁ k₁ (Nat.pos_of_ne_zero hk₁), hp_pos j₂ k₂ (Nat.pos_of_ne_zero hk₂),
      ← smul_sub, real_inner_smul_right, abs_mul, abs_of_pos hR_pos]
    calc 4 * δ = (4 * δ / ζ) * ζ := (div_mul_cancel₀ (4 * δ) hζ_pos.ne').symm
      _ ≤ R * |⟪w, qHat ⟨j₁, k₁⟩ - qHat ⟨j₂, k₂⟩⟫| :=
        mul_le_mul hR_ge (hζ_le ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ hne) hζ_pos.le hR_pos.le

/-- Existence of $\delta$-projection-separated leader targets: a unit negative-orthant direction
`w`, radius `R > 0`, primary leader scalars `lamLead`, and leader positions `pLead` placing `k = 0`
in `upperCornerSet d a₂` along `ℝ • w` and `k > 0` in `hypersphere d R ∩ negOrthant d` with all
coordinates `< -2 * δ`, pairwise `w`-projection separation `≥ 4 * δ`, and norms `> M_out`. -/
theorem exists_delta_separated_leader_targets {d N : ℕ} (hd : 2 ≤ d) {m : Fin N → ℕ}
    (hm : ∀ j : Fin N, 0 < m j) {a₂ δ M_out : ℝ} (ha₂ : 0 < a₂) (hδ : 0 < δ)
    (hM : 0 ≤ M_out) :
    ∃ (w : Token d) (R : ℝ) (lamLead : Fin N → ℝ) (pLead : ∀ j : Fin N, Fin (m j) → Token d),
      w ∈ negOrthant d ∧
      ‖w‖ = 1 ∧
      0 < R ∧
      (∀ j : Fin N, 2 * δ < lamLead j) ∧
      (∀ ⦃j₁ j₂ : Fin N⦄, j₁ < j₂ → lamLead j₂ + 4 * δ ≤ lamLead j₁) ∧
      (∀ j : Fin N, pLead j ⟨0, hm j⟩ = (-lamLead j) • w) ∧
      (∀ j : Fin N, pLead j ⟨0, hm j⟩ ∈ upperCornerSet d a₂) ∧
      (∀ (j : Fin N) (k : Fin (m j)), 0 < k.val →
        pLead j k ∈ hypersphere d R ∩ negOrthant d ∧
        ∀ c : Fin d, (pLead j k).ofLp c < -2 * δ) ∧
      (∀ (p₁ p₂ : (j : Fin N) × Fin (m j)), p₁ ≠ p₂ →
        4 * δ ≤ |⟪w, pLead p₁.1 p₁.2 - pLead p₂.1 p₂.2⟫|) ∧
      (∀ (p₁ p₂ : (j : Fin N) × Fin (m j)), p₁ ≠ p₂ →
        2 * δ ≤ ‖⟪w, pLead p₁.1 p₁.2 - pLead p₂.1 p₂.2⟫ • w‖) ∧
      Function.Injective (fun p : (j : Fin N) × Fin (m j) ↦ pLead p.1 p.2) ∧
      (∀ (j : Fin N) (k : Fin (m j)), M_out < ‖pLead j k‖) := by
  classical
  let Idx := (j : Fin N) × Fin (m j)
  let eIdx : Idx ≃ Fin (Fintype.card Idx) := Fintype.equivFin Idx
  let s : Idx → ℝ := fun p ↦ ((eIdx p).val : ℝ) + 2
  have hs_ge_one : ∀ p : Idx, 1 ≤ s p := fun p ↦ by
    have h0 : (0 : ℝ) ≤ ((eIdx p).val : ℝ) := Nat.cast_nonneg _
    linarith
  have hs_pos : ∀ p : Idx, 0 < s p := fun p ↦ lt_of_lt_of_le zero_lt_one (hs_ge_one p)
  have hs_inj : Function.Injective s := fun p₁ p₂ heq ↦ by
    have hcast : ((eIdx p₁).val : ℝ) = ((eIdx p₂).val : ℝ) := by dsimp [s] at heq; linarith
    exact eIdx.injective (Fin.ext (Nat.cast_injective hcast))
  let qHat : Idx → Token d := fun p ↦ negSpherePoint d 1 (s p)
  have hqHat_mem : ∀ p : Idx, qHat p ∈ hypersphere d 1 ∩ negOrthant d :=
    fun p ↦ negSpherePoint_mem_hypersphere_inter_negOrthant hd zero_lt_one (hs_pos p)
  have hqHat_inj : Function.Injective qHat := fun p₁ p₂ heq ↦
    hs_inj (injOn_negSpherePoint hd zero_lt_one (hs_pos p₁) (hs_pos p₂) heq)
  obtain ⟨w, hw_neg, hw_norm, hw_sep⟩ :=
    exists_unit_negOrthant_inner_ne_zero hd qHat hqHat_inj
  let c₀ : Fin d := ⟨0, by omega⟩
  let wMin : ℝ := Finset.univ.inf' ⟨c₀, Finset.mem_univ c₀⟩ (fun c : Fin d ↦ -w.ofLp c)
  have hwMin_pos : 0 < wMin :=
    (Finset.lt_inf'_iff _).mpr fun c _ ↦ neg_pos.mpr (mem_negOrthant_iff.mp hw_neg c)
  have hwMin_le : ∀ c : Fin d, wMin ≤ -w.ofLp c :=
    fun c ↦ Finset.inf'_le _ (Finset.mem_univ c)
  let lamBase : ℝ := 4 * δ + M_out + 2 * (a₂ / wMin)
  have hdiv_pos : 0 < a₂ / wMin := div_pos ha₂ hwMin_pos
  let lamLead : Fin N → ℝ := fun j ↦ lamBase + ((N - 1 - j.val : ℕ) : ℝ) * (4 * δ)
  have hlam_ge_base : ∀ j : Fin N, lamBase ≤ lamLead j := fun j ↦ by
    have hnonneg : 0 ≤ ((N - 1 - j.val : ℕ) : ℝ) * (4 * δ) :=
      mul_nonneg (Nat.cast_nonneg _) (by positivity)
    dsimp [lamLead]; linarith
  have hlam_ge_4δ : ∀ j : Fin N, 4 * δ ≤ lamLead j := fun j ↦ by
    have hb : 4 * δ ≤ lamBase := by dsimp [lamBase]; linarith
    exact hb.trans (hlam_ge_base j)
  have hlam_sep : ∀ ⦃j₁ j₂ : Fin N⦄, j₁ < j₂ → lamLead j₂ + 4 * δ ≤ lamLead j₁ := by
    intro j₁ j₂ hlt
    have hnat : (N - 1 - j₂.val) + 1 ≤ N - 1 - j₁.val := by
      have hj₁ : j₁.val < j₂.val := hlt
      have hj₂ : j₂.val < N := j₂.isLt
      omega
    have hreal : ((N - 1 - j₂.val : ℕ) : ℝ) + 1 ≤ ((N - 1 - j₁.val : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hmul := mul_le_mul_of_nonneg_right hreal (by positivity : (0 : ℝ) ≤ 4 * δ)
    dsimp [lamLead]; linarith
  let Pairs : Finset (Idx × Idx) := Finset.univ.filter fun pair ↦ pair.1 ≠ pair.2
  have hζ_ex : ∃ ζ : ℝ, 0 < ζ ∧ ∀ p₁ p₂ : Idx, p₁ ≠ p₂ → ζ ≤ |⟪w, qHat p₁ - qHat p₂⟫| := by
    by_cases hP : Pairs.Nonempty
    · refine ⟨Pairs.inf' hP (fun pair ↦ |⟪w, qHat pair.1 - qHat pair.2⟫|), ?_, fun p₁ p₂ hne ↦
          Finset.inf'_le (f := fun pair : Idx × Idx ↦ |⟪w, qHat pair.1 - qHat pair.2⟫|)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ (p₁, p₂), hne⟩)⟩
      rw [Finset.lt_inf'_iff]
      intro pair hp
      exact abs_pos.mpr (hw_sep pair.1 pair.2 (Finset.mem_filter.mp hp).2)
    · refine ⟨1, one_pos, fun p₁ p₂ hne ↦ False.elim (hP ⟨(p₁, p₂), ?_⟩)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ (p₁, p₂), hne⟩
  obtain ⟨ζ, hζ_pos, hζ_le⟩ := hζ_ex
  have hCNorm_ex : ∃ CNorm : ℝ, 0 < CNorm ∧ ∀ p : Idx, ‖rawNegVec d (s p)‖ < CNorm := by
    refine ⟨1 + ∑ p : Idx, ‖rawNegVec d (s p)‖, ?_, fun q ↦ ?_⟩
    · have hsum : 0 ≤ ∑ p : Idx, ‖rawNegVec d (s p)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
    · have hle : ‖rawNegVec d (s q)‖ ≤ ∑ p : Idx, ‖rawNegVec d (s p)‖ :=
        Finset.single_le_sum (f := fun p : Idx ↦ ‖rawNegVec d (s p)‖)
          (fun p _ ↦ norm_nonneg (rawNegVec d (s p))) (Finset.mem_univ q)
      linarith
  obtain ⟨CNorm, hCNorm_pos, hCNorm_gt⟩ := hCNorm_ex
  let R : ℝ := 2 * M_out + 2 * δ * CNorm + 4 * δ / ζ
  have hR_pos : 0 < R := by
    have h1 : 0 < 2 * δ * CNorm := by positivity
    have h2 : 0 < 4 * δ / ζ := div_pos (by positivity) hζ_pos
    dsimp [R]; linarith
  have hR_ge_sep : 4 * δ / ζ ≤ R := by
    have h1 : 0 ≤ 2 * M_out + 2 * δ * CNorm := by positivity
    dsimp [R]; linarith
  let pLead : ∀ j : Fin N, Fin (m j) → Token d :=
    fun j k ↦ if k.val = 0 then (-lamLead j) • w else negSpherePoint d R (s ⟨j, k⟩)
  have hp0 : ∀ j : Fin N, pLead j ⟨0, hm j⟩ = (-lamLead j) • w := fun j ↦ by simp [pLead]
  have hp_zero : ∀ (j : Fin N) (k : Fin (m j)), k.val = 0 → pLead j k = (-lamLead j) • w :=
    fun j k hk ↦ by simp [pLead, hk]
  have hpk_eq : ∀ (j : Fin N) (k : Fin (m j)), 0 < k.val →
      pLead j k = R • qHat ⟨j, k⟩ := fun j k hk ↦ by
    simp only [pLead, hk.ne', ↓reduceIte, qHat]
    exact negSpherePoint_eq_smul d R (s ⟨j, k⟩)
  have hp_sep : ∀ (p₁ p₂ : Idx), p₁ ≠ p₂ →
      4 * δ ≤ |⟪w, pLead p₁.1 p₁.2 - pLead p₂.1 p₂.2⟫| :=
    fun p₁ p₂ hne ↦ inner_sep_pLead hd hw_neg hw_norm hδ hR_pos hζ_pos hR_ge_sep hlam_ge_4δ
      hlam_sep (fun p ↦ (hqHat_mem p).2) hζ_le hp_zero hpk_eq hne
  refine ⟨w, R, lamLead, pLead, hw_neg, hw_norm, hR_pos,
    fun j ↦ by linarith [hlam_ge_4δ j],
    hlam_sep, hp0, ?_, ?_, hp_sep, ?_, ?_, ?_⟩
  · intro j
    rw [hp0 j, mem_upperCornerSet_iff]
    intro c
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hlam_gt : a₂ / wMin < lamLead j := by
      have hb : a₂ / wMin < lamBase := by dsimp [lamBase]; linarith
      exact hb.trans_le (hlam_ge_base j)
    have hlam_pos : 0 < lamLead j := lt_trans hdiv_pos hlam_gt
    calc a₂ = (a₂ / wMin) * wMin := (div_mul_cancel₀ a₂ hwMin_pos.ne').symm
      _ < lamLead j * wMin := mul_lt_mul_of_pos_right hlam_gt hwMin_pos
      _ ≤ lamLead j * (-w.ofLp c) := mul_le_mul_of_nonneg_left (hwMin_le c) hlam_pos.le
      _ = -lamLead j * w.ofLp c := by ring
  · intro j k hk
    have hp_eq : pLead j k = negSpherePoint d R (s ⟨j, k⟩) := by simp [pLead, hk.ne']
    rw [hp_eq]
    refine ⟨negSpherePoint_mem_hypersphere_inter_negOrthant hd hR_pos (hs_pos ⟨j, k⟩),
      fun c ↦ ?_⟩
    have hR_ge : 2 * δ * CNorm ≤ R := by
      have h2 : 0 < 4 * δ / ζ := div_pos (by positivity) hζ_pos
      dsimp [R]; linarith
    exact negSpherePoint_coord_lt_neg hd hR_pos (hs_ge_one ⟨j, k⟩) hCNorm_pos
      (hCNorm_gt ⟨j, k⟩) hR_ge c
  · intro p₁ p₂ hne
    rw [norm_smul, Real.norm_eq_abs, hw_norm, mul_one]
    linarith [hp_sep p₁ p₂ hne]
  · intro p₁ p₂ heq
    by_contra hne
    have h4δ := hp_sep p₁ p₂ hne
    dsimp only at heq
    rw [heq, sub_self, inner_zero_right, abs_zero] at h4δ
    linarith
  · intro j k
    by_cases hk : k.val = 0
    · have hp_eq : pLead j k = (-lamLead j) • w := by simp [pLead, hk]
      have hlam_gt : M_out < lamLead j := by
        have hb : M_out < lamBase := by dsimp [lamBase]; linarith
        exact hb.trans_le (hlam_ge_base j)
      have hlam_pos : 0 < lamLead j := lt_of_le_of_lt hM hlam_gt
      rw [hp_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hlam_pos, hw_norm, mul_one]
      exact hlam_gt
    · have hmem := negSpherePoint_mem_hypersphere_inter_negOrthant hd hR_pos (hs_pos ⟨j, k⟩)
      have hp_eq : pLead j k = negSpherePoint d R (s ⟨j, k⟩) := by simp [pLead, hk]
      rw [hp_eq, mem_hypersphere_iff.mp hmem.1]
      have h1 : 0 < 2 * δ * CNorm := by positivity
      have h2 : 0 < 4 * δ / ζ := div_pos (by positivity) hζ_pos
      dsimp [R]; linarith

/-! ### Section 5.3: Feed-Forward Chains, Block Wrappers, and Leader Placement -/

/-- Sequential evaluation of a list of feed-forward layers on a token sequence. -/
noncomputable def evalFFChain {d d' n : ℕ} (ffs : List (FFLayer d d'))
    (X : TokenSeq d n) : TokenSeq d n :=
  ffs.foldl (fun Y p ↦ p.evalSeq Y) X

/-- Definitional unfolding of `evalFFChain`. -/
theorem evalFFChain_def {d d' n : ℕ} (ffs : List (FFLayer d d')) (X : TokenSeq d n) :
    evalFFChain ffs X = ffs.foldl (fun Y p ↦ p.evalSeq Y) X := by
  unfold evalFFChain; rfl

/-- Evaluating an empty feed-forward chain leaves the sequence unchanged. -/
@[simp] theorem evalFFChain_nil {d d' n : ℕ} (X : TokenSeq d n) :
    evalFFChain ([] : List (FFLayer d d')) X = X := by
  unfold evalFFChain; rfl

/-- Evaluating `p :: ffs` applies `p.evalSeq` followed by `evalFFChain ffs`. -/
@[simp] theorem evalFFChain_cons {d d' n : ℕ} (p : FFLayer d d') (ffs : List (FFLayer d d'))
    (X : TokenSeq d n) :
    evalFFChain (p :: ffs) X = evalFFChain ffs (p.evalSeq X) := by
  unfold evalFFChain; rfl

/-- Evaluating a concatenated feed-forward chain composes the two sub-chains sequentially. -/
@[simp] theorem evalFFChain_append {d d' n : ℕ} (ffs₁ ffs₂ : List (FFLayer d d'))
    (X : TokenSeq d n) :
    evalFFChain (ffs₁ ++ ffs₂) X = evalFFChain ffs₂ (evalFFChain ffs₁ X) := by
  unfold evalFFChain; exact List.foldl_append

private noncomputable def evalFFChainToken {d d' : ℕ} (ffs : List (FFLayer d d'))
    (x : Token d) : Token d :=
  ffs.foldl (fun y p ↦ p.evalToken y) x

private lemma evalFFChainToken_nil {d d' : ℕ} (x : Token d) :
    evalFFChainToken ([] : List (FFLayer d d')) x = x := rfl

private lemma evalFFChainToken_cons {d d' : ℕ} (p : FFLayer d d') (ffs : List (FFLayer d d'))
    (x : Token d) :
    evalFFChainToken (p :: ffs) x = evalFFChainToken ffs (p.evalToken x) := rfl

private lemma evalFFChainToken_append {d d' : ℕ} (ffs₁ ffs₂ : List (FFLayer d d'))
    (x : Token d) :
    evalFFChainToken (ffs₁ ++ ffs₂) x = evalFFChainToken ffs₂ (evalFFChainToken ffs₁ x) :=
  List.foldl_append

private lemma evalFFChain_apply {d d' n : ℕ} (ffs : List (FFLayer d d')) (X : TokenSeq d n)
    (i : Fin n) :
    evalFFChain ffs X i = evalFFChainToken ffs (X i) := by
  induction ffs generalizing X with
  | nil => simp [evalFFChainToken_nil]
  | cons p ffs ih => rw [evalFFChain_cons]; exact ih (p.evalSeq X)

/-- Convert a list of feed-forward layers into a transformer with identity self-attention in
every block. -/
def ffChainToIdTransformer {d d' : ℕ} (ffs : List (FFLayer d d')) : Transformer d d' :=
  ffs.map fun p ↦ ⟨p, SALayer.id d⟩

/-- Definitional unfolding of `ffChainToIdTransformer`. -/
theorem ffChainToIdTransformer_def {d d' : ℕ} (ffs : List (FFLayer d d')) :
    ffChainToIdTransformer ffs = ffs.map fun p ↦ ⟨p, SALayer.id d⟩ := by
  unfold ffChainToIdTransformer; rfl

/-- The block depth of `ffChainToIdTransformer ffs` equals `ffs.length`. -/
@[simp] theorem length_ffChainToIdTransformer {d d' : ℕ} (ffs : List (FFLayer d d')) :
    (ffChainToIdTransformer ffs).length = ffs.length := by
  unfold ffChainToIdTransformer; exact List.length_map _

/-- Every block in `ffChainToIdTransformer ffs` satisfies `IsLowRankOrScalar`. -/
theorem isLowRankOrScalar_ffChainToIdTransformer {d d' : ℕ} (ffs : List (FFLayer d d')) :
    (ffChainToIdTransformer ffs).IsLowRankOrScalar := by
  intro B hB
  unfold ffChainToIdTransformer at hB
  rcases List.mem_map.mp hB with ⟨_, _, rfl⟩
  exact SALayer.isLowRankOrScalar_id d

/-- Hardmax evaluation of `ffChainToIdTransformer ffs` equals `evalFFChain ffs`. -/
@[simp] theorem evalHardmax_ffChainToIdTransformer {d d' n : ℕ} (ffs : List (FFLayer d d'))
    (X : TokenSeq d n) :
    (ffChainToIdTransformer ffs).evalHardmax X = evalFFChain ffs X := by
  induction ffs generalizing X with
  | nil => unfold ffChainToIdTransformer; simp
  | cons p ffs ih =>
    have hcons : ffChainToIdTransformer (p :: ffs) =
        ⟨p, SALayer.id d⟩ :: ffChainToIdTransformer ffs := by
      unfold ffChainToIdTransformer; rfl
    have hblk : (⟨p, SALayer.id d⟩ : TransformerBlock d d').evalHardmax X = p.evalSeq X :=
      SALayer.evalHardmax_id (p.evalSeq X)
    rw [hcons, Transformer.evalHardmax_cons, hblk, evalFFChain_cons]
    exact ih (p.evalSeq X)

/-- Softmax evaluation of `ffChainToIdTransformer ffs` equals `evalFFChain ffs` at any
temperature `τ`. -/
@[simp] theorem evalSoftmax_ffChainToIdTransformer {d d' n : ℕ} (τ : ℝ)
    (ffs : List (FFLayer d d')) (X : TokenSeq d n) :
    (ffChainToIdTransformer ffs).evalSoftmax τ X = evalFFChain ffs X := by
  induction ffs generalizing X with
  | nil => unfold ffChainToIdTransformer; simp
  | cons p ffs ih =>
    have hcons : ffChainToIdTransformer (p :: ffs) =
        ⟨p, SALayer.id d⟩ :: ffChainToIdTransformer ffs := by
      unfold ffChainToIdTransformer; rfl
    have hblk : (⟨p, SALayer.id d⟩ : TransformerBlock d d').evalSoftmax τ X = p.evalSeq X :=
      SALayer.evalSoftmax_id τ (p.evalSeq X)
    rw [hcons, Transformer.evalSoftmax_cons, hblk, evalFFChain_cons]
    exact ih (p.evalSeq X)

/-- Convert a non-empty list of feed-forward layers into a transformer whose final block uses
self-attention `saLast` and all earlier blocks use `SALayer.id d`. -/
def ffChainWithLastSA {d d' : ℕ} (ffs : List (FFLayer d d')) (saLast : SALayer d) :
    Transformer d d' :=
  match ffs.reverse with
  | [] => []
  | pLast :: revInit =>
    (revInit.reverse.map fun p ↦ ⟨p, SALayer.id d⟩) ++ [⟨pLast, saLast⟩]

private lemma ffChainWithLastSA_eq_of_reverse_cons {d d' : ℕ} {ffs : List (FFLayer d d')}
    {pLast : FFLayer d d'} {revInit : List (FFLayer d d')} (saLast : SALayer d)
    (hrev : ffs.reverse = pLast :: revInit) :
    ffChainWithLastSA ffs saLast =
      ffChainToIdTransformer revInit.reverse ++ [⟨pLast, saLast⟩] := by
  unfold ffChainWithLastSA ffChainToIdTransformer
  simp [hrev]

/-- The block depth of `ffChainWithLastSA ffs saLast` equals `ffs.length`. -/
@[simp] theorem length_ffChainWithLastSA {d d' : ℕ} (ffs : List (FFLayer d d'))
    (saLast : SALayer d) :
    (ffChainWithLastSA ffs saLast).length = ffs.length := by
  cases hrev : ffs.reverse with
  | nil =>
    unfold ffChainWithLastSA
    simp [List.reverse_eq_nil_iff.mp hrev]
  | cons pLast revInit =>
    have hffs_eq : ffs = revInit.reverse ++ [pLast] := by
      simpa using congrArg List.reverse hrev
    rw [ffChainWithLastSA_eq_of_reverse_cons saLast hrev, List.length_append,
      length_ffChainToIdTransformer, hffs_eq, List.length_append]
    rfl

/-- If `saLast.IsLowRankOrScalar`, then `ffChainWithLastSA ffs saLast` satisfies
`Transformer.IsLowRankOrScalar`. -/
theorem isLowRankOrScalar_ffChainWithLastSA {d d' : ℕ} (ffs : List (FFLayer d d'))
    {saLast : SALayer d} (hsa : saLast.IsLowRankOrScalar) :
    (ffChainWithLastSA ffs saLast).IsLowRankOrScalar := by
  cases hrev : ffs.reverse with
  | nil => unfold ffChainWithLastSA; simp [hrev]
  | cons pLast revInit =>
    rw [ffChainWithLastSA_eq_of_reverse_cons saLast hrev, Transformer.isLowRankOrScalar_append]
    refine ⟨isLowRankOrScalar_ffChainToIdTransformer _, ?_⟩
    rw [Transformer.isLowRankOrScalar_cons]
    exact ⟨hsa, Transformer.isLowRankOrScalar_nil⟩

/-- On any non-empty feed-forward chain `ffs`, softmax evaluation of `ffChainWithLastSA ffs saLast`
applies `saLast.evalSoftmax τ` to `evalFFChain ffs X`. -/
theorem evalSoftmax_ffChainWithLastSA {d d' n : ℕ} (τ : ℝ) {ffs : List (FFLayer d d')}
    (hffs : ffs ≠ []) (saLast : SALayer d) (X : TokenSeq d n) :
    (ffChainWithLastSA ffs saLast).evalSoftmax τ X =
      saLast.evalSoftmax τ (evalFFChain ffs X) := by
  cases hrev : ffs.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hffs
  | cons pLast revInit =>
    have hffs_eq : ffs = revInit.reverse ++ [pLast] := by
      simpa using congrArg List.reverse hrev
    rw [ffChainWithLastSA_eq_of_reverse_cons saLast hrev, Transformer.evalSoftmax_append,
      evalSoftmax_ffChainToIdTransformer, Transformer.evalSoftmax_cons,
      Transformer.evalSoftmax_nil]
    conv_rhs => rw [hffs_eq, evalFFChain_append, evalFFChain_cons, evalFFChain_nil]
    rfl

/-- On any non-empty feed-forward chain `ffs`, hardmax evaluation of `ffChainWithLastSA ffs saLast`
applies `saLast.evalHardmax` to `evalFFChain ffs X`. -/
theorem evalHardmax_ffChainWithLastSA {d d' n : ℕ} {ffs : List (FFLayer d d')}
    (hffs : ffs ≠ []) (saLast : SALayer d) (X : TokenSeq d n) :
    (ffChainWithLastSA ffs saLast).evalHardmax X =
      saLast.evalHardmax (evalFFChain ffs X) := by
  cases hrev : ffs.reverse with
  | nil => exact absurd (List.reverse_eq_nil_iff.mp hrev) hffs
  | cons pLast revInit =>
    have hffs_eq : ffs = revInit.reverse ++ [pLast] := by
      simpa using congrArg List.reverse hrev
    rw [ffChainWithLastSA_eq_of_reverse_cons saLast hrev, Transformer.evalHardmax_append,
      evalHardmax_ffChainToIdTransformer, Transformer.evalHardmax_cons,
      Transformer.evalHardmax_nil]
    conv_rhs => rw [hffs_eq, evalFFChain_append, evalFFChain_cons, evalFFChain_nil]
    rfl

/-- Existence of `1 + ∑ j, m j` feed-forward layers of width `4` shifting all tokens by `u` into
`closedHypercube d a₁ a₂` and placing the first `m j` tokens of each sequence `X j` at `pLead j`
while leaving all non-leader tokens at `X j i + u`. -/
theorem exists_leader_placement_ff_chain {d N : ℕ} {n m : Fin N → ℕ}
    (hmn : ∀ j : Fin N, m j ≤ n j)
    (X : ∀ j : Fin N, TokenSeq d (n j))
    (hX_inj : Function.Injective (fun p : (j : Fin N) × Fin (n j) ↦ X p.1 p.2))
    (u : Token d) {a₁ a₂ : ℝ}
    (hBox : ∀ (j : Fin N) (i : Fin (n j)), X j i + u ∈ closedHypercube d a₁ a₂)
    (pLead : ∀ j : Fin N, Fin (m j) → Token d)
    (hpLead_inj : Function.Injective (fun p : (j : Fin N) × Fin (m j) ↦ pLead p.1 p.2))
    (hpLead_out : ∀ (j : Fin N) (k : Fin (m j)), pLead j k ∉ closedHypercube d a₁ a₂) :
    ∃ ffs : List (FFLayer d 4),
      ffs ≠ [] ∧
      ffs.length = 1 + (∑ j : Fin N, m j) ∧
      ∀ j : Fin N, evalFFChain ffs (X j) = leaderPlacedSeq (X j) u (pLead j) := by
  classical
  let TotalIdx := (j : Fin N) × Fin (n j)
  let LeadIdx := (j : Fin N) × Fin (m j)
  let M : ℕ := Fintype.card TotalIdx
  let K : ℕ := Fintype.card LeadIdx
  have hK_eq : K = ∑ j : Fin N, m j := by simp [K, LeadIdx]
  let eTot : TotalIdx ≃ Fin M := Fintype.equivFin TotalIdx
  let eLead : LeadIdx ≃ Fin K := Fintype.equivFin LeadIdx
  let emb : LeadIdx → TotalIdx :=
    fun p ↦ ⟨p.1, ⟨p.2.val, Nat.lt_of_lt_of_le p.2.isLt (hmn p.1)⟩⟩
  let stageSeq : ℕ → TotalIdx → Token d := fun t q ↦
    if hi : q.2.val < m q.1 then
      if (eLead ⟨q.1, ⟨q.2.val, hi⟩⟩).val < t then pLead q.1 ⟨q.2.val, hi⟩ else X q.1 q.2 + u
    else
      X q.1 q.2 + u
  have hstage_default : ∀ (t : ℕ) (q : TotalIdx),
      ¬ (∃ hi : q.2.val < m q.1, (eLead ⟨q.1, ⟨q.2.val, hi⟩⟩).val < t) →
      stageSeq t q = X q.1 q.2 + u := by
    intro t q hnot
    dsimp only [stageSeq]
    split_ifs with hi ht'
    · exact False.elim (hnot ⟨hi, ht'⟩)
    · rfl
    · rfl
  have hstage_inj : ∀ t : ℕ, Function.Injective (stageSeq t) := by
    intro t q₁ q₂ heq
    by_cases h₁ : ∃ hi₁ : q₁.2.val < m q₁.1, (eLead ⟨q₁.1, ⟨q₁.2.val, hi₁⟩⟩).val < t <;>
      by_cases h₂ : ∃ hi₂ : q₂.2.val < m q₂.1, (eLead ⟨q₂.1, ⟨q₂.2.val, hi₂⟩⟩).val < t
    · rcases h₁ with ⟨hi₁, ht₁⟩
      rcases h₂ with ⟨hi₂, ht₂⟩
      have heq' : pLead q₁.1 ⟨q₁.2.val, hi₁⟩ = pLead q₂.1 ⟨q₂.2.val, hi₂⟩ := by
        simpa [stageSeq, hi₁, ht₁, hi₂, ht₂] using heq
      have hp := @hpLead_inj ⟨q₁.1, ⟨q₁.2.val, hi₁⟩⟩ ⟨q₂.1, ⟨q₂.2.val, hi₂⟩⟩ heq'
      simpa [emb] using congrArg emb hp
    · rcases h₁ with ⟨hi₁, ht₁⟩
      rw [hstage_default t q₂ h₂] at heq
      have heq' : pLead q₁.1 ⟨q₁.2.val, hi₁⟩ = X q₂.1 q₂.2 + u := by
        simpa [stageSeq, hi₁, ht₁] using heq
      exact False.elim (hpLead_out q₁.1 ⟨q₁.2.val, hi₁⟩ (heq' ▸ hBox q₂.1 q₂.2))
    · rcases h₂ with ⟨hi₂, ht₂⟩
      rw [hstage_default t q₁ h₁] at heq
      have heq' : X q₁.1 q₁.2 + u = pLead q₂.1 ⟨q₂.2.val, hi₂⟩ := by
        simpa [stageSeq, hi₂, ht₂] using heq
      exact False.elim (hpLead_out q₂.1 ⟨q₂.2.val, hi₂⟩ (heq'.symm ▸ hBox q₁.1 q₁.2))
    · rw [hstage_default t q₁ h₁, hstage_default t q₂ h₂] at heq
      exact @hX_inj q₁ q₂ (add_right_cancel heq)
  have hind : ∀ t : ℕ, t ≤ K →
      ∃ ffs : List (FFLayer d 4),
        ffs.length = t ∧
        ∀ q : TotalIdx, evalFFChainToken ffs (X q.1 q.2 + u) = stageSeq t q := by
    intro t ht
    induction t with
    | zero => exact ⟨[], rfl, fun q ↦ by simp [evalFFChainToken_nil, stageSeq]⟩
    | succ t ih =>
      obtain ⟨ffs, hlen, hprev⟩ := ih (Nat.le_of_succ_le ht)
      let p_t : LeadIdx := eLead.symm ⟨t, ht⟩
      let q_t : TotalIdx := emb p_t
      have hx_inj : Function.Injective (fun r : Fin M ↦ stageSeq t (eTot.symm r)) :=
        (hstage_inj t).comp eTot.symm.injective
      obtain ⟨pFF₃, _, heval_qt, heval_other⟩ :=
        exists_hat_ff_layer hx_inj (eTot q_t) (stageSeq (t + 1) q_t)
      let pFF₄ : FFLayer d 4 := pFF₃.padWidth (by decide : 3 ≤ 4)
      refine ⟨ffs ++ [pFF₄], by simp [hlen], fun q ↦ ?_⟩
      rw [evalFFChainToken_append, evalFFChainToken_cons, evalFFChainToken_nil, hprev q,
        FFLayer.evalToken_padWidth]
      by_cases hqq : q = q_t
      · subst hqq
        simpa using heval_qt
      · have hfix : pFF₃.evalToken (stageSeq t q) = stageSeq t q := by
          simpa using heval_other (eTot q) (eTot.injective.ne hqq)
        rw [hfix]
        by_cases hi : q.2.val < m q.1
        · let p : LeadIdx := ⟨q.1, ⟨q.2.val, hi⟩⟩
          have hval_ne : (eLead p).val ≠ t := by
            intro hval_eq
            have hp_eq : p = p_t := by
              apply eLead.injective
              rw [Equiv.apply_symm_apply]
              exact Fin.ext hval_eq
            exact hqq (by simpa [q_t, emb, p] using congrArg emb hp_eq)
          have hiff : ((eLead p).val < t) ↔ ((eLead p).val < t + 1) := by omega
          simp only [stageSeq, hi, ↓reduceDIte]
          change (if (eLead p).val < t then pLead q.1 ⟨q.2.val, hi⟩ else X q.1 q.2 + u) =
            (if (eLead p).val < t + 1 then pLead q.1 ⟨q.2.val, hi⟩ else X q.1 q.2 + u)
          simp only [hiff]
        · simp [stageSeq, hi]
  obtain ⟨ffsPlace, hlenPlace, hevalPlace⟩ := hind K le_rfl
  let pShift : FFLayer d 4 := (FFLayer.constShift u).padWidth (by decide : 1 ≤ 4)
  refine ⟨pShift :: ffsPlace, List.cons_ne_nil _ _, ?_, fun j ↦ ?_⟩
  · rw [List.length_cons, hlenPlace, hK_eq, Nat.add_comm]
  · ext i c
    rw [evalFFChain_apply, evalFFChainToken_cons]
    have hshift : pShift.evalToken (X j i) = X j i + u := by simp [pShift]
    rw [hshift, hevalPlace ⟨j, i⟩]
    dsimp only [stageSeq]
    by_cases hi : i.val < m j
    · have hltK : (eLead ⟨j, ⟨i.val, hi⟩⟩).val < K := (eLead ⟨j, ⟨i.val, hi⟩⟩).isLt
      simp [hi, hltK]
    · simp [hi, leaderPlacedSeq_apply_of_le _ _ _ (not_lt.mp hi)]

/-! ### Section 5.4: Single-Block Hardmax Collapse -/

/-- Single hardmax collapse block with identity feed-forward layer and `(0, I_d, I_d)`
self-attention. -/
noncomputable def hardmaxCollapseBlock (d d' : ℕ) : TransformerBlock d d' :=
  ⟨FFLayer.id d d', ⟨0, 1, 1⟩⟩

/-- Definitional unfolding of `hardmaxCollapseBlock`. -/
theorem hardmaxCollapseBlock_def (d d' : ℕ) :
    hardmaxCollapseBlock d d' = ⟨FFLayer.id d d', ⟨0, 1, 1⟩⟩ := by
  unfold hardmaxCollapseBlock; rfl

/-- The hardmax collapse block satisfies `TransformerBlock.IsLowRankOrScalar`. -/
theorem isLowRankOrScalar_hardmaxCollapseBlock (d d' : ℕ) :
    (hardmaxCollapseBlock d d').IsLowRankOrScalar :=
  ⟨⟨1, by simp [hardmaxCollapseBlock]⟩, Or.inl ⟨1, by simp [hardmaxCollapseBlock]⟩⟩

private lemma leaderPlacedSeq_mem_box_of_not_mem {d m n : ℕ} {a₁ a₂ : ℝ}
    {X : TokenSeq d n} {u : Token d} (hBox : ∀ i : Fin n, X i + u ∈ closedHypercube d a₁ a₂)
    (pLead : Fin m → Token d) :
    ∀ ℓ ∉ leaderIndexSet m n, leaderPlacedSeq X u pLead ℓ ∈ closedHypercube d a₁ a₂ := by
  intro ℓ hℓ
  rw [mem_leaderIndexSet_iff] at hℓ
  rw [leaderPlacedSeq_apply_of_le X u pLead (not_lt.mp hℓ)]
  exact hBox ℓ

private lemma leaderPlacedSeq_mem_neg_of_mem_ne {d m n : ℕ} {R : ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (X : TokenSeq d n) (u : Token d)
    {pLead : Fin m → Token d}
    (hpk : ∀ k : Fin m, 0 < k.val → pLead k ∈ hypersphere d R ∩ negOrthant d) :
    ∀ ℓ ∈ leaderIndexSet m n, ℓ ≠ ⟨0, lt_of_lt_of_le hm hmn⟩ →
      leaderPlacedSeq X u pLead ℓ ∈ hypersphere d R ∩ negOrthant d := by
  intro ℓ hℓ hne
  have hlt : ℓ.val < m := mem_leaderIndexSet_iff.mp hℓ
  have hpos : 0 < ℓ.val := Nat.pos_of_ne_zero fun h0 ↦ hne (Fin.ext h0)
  rw [leaderPlacedSeq_apply_of_lt X u pLead hlt]
  exact hpk ⟨ℓ.val, hlt⟩ hpos

/-- Under score matrix $A = I_d$, every token of `leaderPlacedSeq X u pLead` has singleton hardmax
cluster: secondary leaders `0 < i < m` attend to `{i}`, while index `0` and all non-leaders `i ≥ m`
attend to `{⟨0, _⟩}`. -/
theorem hardmaxCluster_leaderPlacedSeq {d m n : ℕ} [NeZero d] {a₁ a₂ R : ℝ}
    (hm : 0 < m) (hmn : m ≤ n) (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂)
    {X : TokenSeq d n} (hX_inj : Function.Injective X)
    {u : Token d} (hBox : ∀ i : Fin n, X i + u ∈ closedHypercube d a₁ a₂)
    {pLead : Fin m → Token d} (hpLead_inj : Function.Injective pLead)
    (hp0 : pLead ⟨0, hm⟩ ∈ upperCornerSet d a₂)
    (hpk : ∀ k : Fin m, 0 < k.val → pLead k ∈ hypersphere d R ∩ negOrthant d)
    (i : Fin n) :
    hardmaxCluster (leaderPlacedSeq X u pLead) (1 : Matrix (Fin d) (Fin d) ℝ) i =
      if i ∈ leaderIndexSet m n ∧ i ≠ ⟨0, lt_of_lt_of_le hm hmn⟩ then {i}
      else {⟨0, lt_of_lt_of_le hm hmn⟩} := by
  have hp_out := not_mem_closedHypercube_of_leader_targets hm ha₁ hp0 hpk
  have hInj := injective_leaderPlacedSeq hX_inj hBox hpLead_inj hp_out
  have hLeader : leaderPlacedSeq X u pLead ⟨0, lt_of_lt_of_le hm hmn⟩ ∈ upperCornerSet d a₂ := by
    rw [leaderPlacedSeq_apply_of_lt X u pLead hm]; exact hp0
  simpa using hardmaxCluster_collapse_box_upperCorner zero_lt_one ha₁ ha₁₂ hInj
    (leaderPlacedSeq_mem_box_of_not_mem hBox pLead) hLeader
    (leaderPlacedSeq_mem_neg_of_mem_ne hm hmn X u hpk) i

/-- Evaluating `hardmaxCollapseBlock d d'` on `leaderPlacedSeq X u pLead` yields
`partialClusterEquilibrium` with leader set `leaderIndexSet m n` and primary leader index `0`. -/
theorem evalHardmax_hardmaxCollapseBlock_leaderPlacedSeq {d m n : ℕ} (d' : ℕ) [NeZero d]
    {a₁ a₂ R : ℝ} (hm : 0 < m) (hmn : m ≤ n) (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂)
    {X : TokenSeq d n} (hX_inj : Function.Injective X)
    {u : Token d} (hBox : ∀ i : Fin n, X i + u ∈ closedHypercube d a₁ a₂)
    {pLead : Fin m → Token d} (hpLead_inj : Function.Injective pLead)
    (hp0 : pLead ⟨0, hm⟩ ∈ upperCornerSet d a₂)
    (hpk : ∀ k : Fin m, 0 < k.val → pLead k ∈ hypersphere d R ∩ negOrthant d) :
    (hardmaxCollapseBlock d d').evalHardmax (leaderPlacedSeq X u pLead) =
      partialClusterEquilibrium (leaderPlacedSeq X u pLead) (leaderIndexSet m n)
        ⟨0, lt_of_lt_of_le hm hmn⟩ := by
  have hp_out := not_mem_closedHypercube_of_leader_targets hm ha₁ hp0 hpk
  have hInj := injective_leaderPlacedSeq hX_inj hBox hpLead_inj hp_out
  have hLeader : leaderPlacedSeq X u pLead ⟨0, lt_of_lt_of_le hm hmn⟩ ∈ upperCornerSet d a₂ := by
    rw [leaderPlacedSeq_apply_of_lt X u pLead hm]; exact hp0
  have hblk : (hardmaxCollapseBlock d d').evalHardmax (leaderPlacedSeq X u pLead) =
      (⟨0, 1, 1⟩ : SALayer d).evalHardmax (leaderPlacedSeq X u pLead) := by
    unfold hardmaxCollapseBlock
    change (⟨0, 1, 1⟩ : SALayer d).evalHardmax
      ((FFLayer.id d d').evalSeq (leaderPlacedSeq X u pLead)) = _
    rw [FFLayer.evalSeq_id]
  rw [hblk]
  exact evalHardmax_collapse_box_upperCorner ha₁ ha₁₂ hInj
    (leaderPlacedSeq_mem_box_of_not_mem hBox pLead) hLeader
    (leaderPlacedSeq_mem_neg_of_mem_ne hm hmn X u hpk)

/-- Evaluating `hardmaxCollapseBlock d d'` on `leaderPlacedSeq X u pLead` collapses the sequence
token set onto `Set.range pLead`. -/
theorem range_evalHardmax_hardmaxCollapseBlock_leaderPlacedSeq {d m n : ℕ} (d' : ℕ) [NeZero d]
    {a₁ a₂ R : ℝ} (hm : 0 < m) (hmn : m ≤ n) (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂)
    {X : TokenSeq d n} (hX_inj : Function.Injective X)
    {u : Token d} (hBox : ∀ i : Fin n, X i + u ∈ closedHypercube d a₁ a₂)
    {pLead : Fin m → Token d} (hpLead_inj : Function.Injective pLead)
    (hp0 : pLead ⟨0, hm⟩ ∈ upperCornerSet d a₂)
    (hpk : ∀ k : Fin m, 0 < k.val → pLead k ∈ hypersphere d R ∩ negOrthant d) :
    Set.range ((hardmaxCollapseBlock d d').evalHardmax (leaderPlacedSeq X u pLead)) =
      Set.range pLead := by
  rw [evalHardmax_hardmaxCollapseBlock_leaderPlacedSeq d' hm hmn ha₁ ha₁₂ hX_inj hBox hpLead_inj
    hp0 hpk]
  have hi₁ : (⟨0, lt_of_lt_of_le hm hmn⟩ : Fin n) ∈ leaderIndexSet m n :=
    mem_leaderIndexSet_iff.mpr hm
  rw [range_partialClusterEquilibrium _ hi₁, image_leaderIndexSet_leaderPlacedSeq hmn]

/-! ### Section 5.5: Exact Output Interpolation Transformer -/

/-- Existence of `∑ j, m j` blocks of width `4` with identity self-attention mapping collapsed
`m j`-token sequences `Z j` (with globally distinct representatives `rep j k` disjoint from all
target tokens `Y j' k'`) onto the exact target token sets `Set.range (Y j)` under both hardmax and
softmax evaluation. -/
theorem exists_interpolation_transformer {d N : ℕ} {n m : Fin N → ℕ}
    (Z : ∀ j : Fin N, TokenSeq d (n j))
    (Y : ∀ j : Fin N, TokenSeq d (m j))
    (rep : ∀ j : Fin N, Fin (m j) → Token d)
    (hZ_range : ∀ j : Fin N, Set.range (Z j) = Set.range (rep j))
    (hrep_inj : Function.Injective (fun p : (j : Fin N) × Fin (m j) ↦ rep p.1 p.2))
    (hdisj : ∀ (j : Fin N) (k : Fin (m j)) (j' : Fin N) (k' : Fin (m j')),
      rep j k ≠ Y j' k') :
    ∃ T_int : Transformer d 4,
      T_int.length = (∑ j : Fin N, m j) ∧
      T_int.IsLowRankOrScalar ∧
      (∀ (τ : ℝ) (j : Fin N), T_int.evalSoftmax τ (Z j) = T_int.evalHardmax (Z j)) ∧
      (∀ j : Fin N, Set.range (T_int.evalHardmax (Z j)) = Set.range (Y j)) := by
  classical
  let Idx := (j : Fin N) × Fin (m j)
  let K : ℕ := Fintype.card Idx
  have hK_eq : K = ∑ j : Fin N, m j := by simp [K, Idx]
  let e : Idx ≃ Fin K := Fintype.equivFin Idx
  let src : Fin K → Token d := fun r ↦ rep (e.symm r).1 (e.symm r).2
  let dst : Fin K → Token d := fun r ↦ Y (e.symm r).1 (e.symm r).2
  have hsrc_inj : Function.Injective src := hrep_inj.comp e.symm.injective
  have hsrc_dst_ne : ∀ r₁ r₂ : Fin K, src r₁ ≠ dst r₂ :=
    fun r₁ r₂ ↦ hdisj (e.symm r₁).1 (e.symm r₁).2 (e.symm r₂).1 (e.symm r₂).2
  let AllPts : Finset (Token d) := Finset.univ.image src ∪ Finset.univ.image dst
  have hind : ∀ t : ℕ, t ≤ K →
      ∃ ffs : List (FFLayer d 4),
        ffs.length = t ∧
        (∀ r : Fin K, r.val < t → evalFFChainToken ffs (src r) = dst r) ∧
        (∀ r : Fin K, t ≤ r.val → evalFFChainToken ffs (src r) = src r) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨[], rfl, fun _ hr ↦ absurd hr (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
    | succ t ih =>
      obtain ⟨ffs, hlen, hlt_prev, hge_prev⟩ := ih (Nat.le_of_succ_le ht)
      let r₀ : Fin K := ⟨t, ht⟩
      obtain ⟨pFF₃, _, heval_r₀, heval_other⟩ :=
        exists_hat_ff_layer_finset AllPts (src r₀) (dst r₀)
      let pFF₄ : FFLayer d 4 := pFF₃.padWidth (by decide : 3 ≤ 4)
      refine ⟨ffs ++ [pFF₄], by simp [hlen], ?_, ?_⟩
      · intro r hr
        rw [evalFFChainToken_append, evalFFChainToken_cons, evalFFChainToken_nil]
        by_cases hrt : r.val < t
        · rw [hlt_prev r hrt, FFLayer.evalToken_padWidth]
          have hmem : dst r ∈ AllPts :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem dst (Finset.mem_univ r))
          exact heval_other (dst r) hmem (hsrc_dst_ne r₀ r).symm
        · have hr_val : r.val = t := by omega
          have hreq : r = r₀ := Fin.ext hr_val
          subst hreq
          rw [hge_prev r₀ le_rfl, FFLayer.evalToken_padWidth, heval_r₀]
      · intro r hr
        rw [evalFFChainToken_append, evalFFChainToken_cons, evalFFChainToken_nil,
          hge_prev r (Nat.le_of_succ_le hr), FFLayer.evalToken_padWidth]
        have hmem : src r ∈ AllPts :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem src (Finset.mem_univ r))
        have hr_ne : r ≠ r₀ := fun heq ↦ by
          have hv : r.val = t := congrArg Fin.val heq
          omega
        exact heval_other (src r) hmem (hsrc_inj.ne hr_ne)
  obtain ⟨ffs, hlen, hmapped, _⟩ := hind K le_rfl
  let T_int : Transformer d 4 := ffChainToIdTransformer ffs
  refine ⟨T_int, ?_, isLowRankOrScalar_ffChainToIdTransformer ffs, ?_, ?_⟩
  · rw [length_ffChainToIdTransformer, hlen, hK_eq]
  · intro τ j
    simp [T_int]
  · intro j
    have heq_seq : T_int.evalHardmax (Z j) = (evalFFChainToken ffs) ∘ (Z j) := by
      ext i c
      simp only [T_int, evalHardmax_ffChainToIdTransformer, Function.comp_apply,
        evalFFChain_apply]
    have heq_rep : (evalFFChainToken ffs) ∘ (rep j) = Y j := by
      ext k c
      let p : Idx := ⟨j, k⟩
      have hmap_k := hmapped (e p) (e p).isLt
      have hsrc_k : src (e p) = rep j k := by
        dsimp only [src]
        rw [Equiv.symm_apply_apply]
      have hdst_k : dst (e p) = Y j k := by
        dsimp only [dst]
        rw [Equiv.symm_apply_apply]
      rw [hsrc_k, hdst_k] at hmap_k
      simp [Function.comp_apply, hmap_k]
    rw [heq_seq, Set.range_comp, hZ_range j, ← Set.range_comp, heq_rep]

end Papers.arxiv_2502_02270

end
