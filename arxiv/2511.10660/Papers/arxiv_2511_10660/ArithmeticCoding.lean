module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihang Zhang, Muchen Li, Ziao Wang, Renjie Liao, and Lele Wang, "Test-Time Steering for Lossless
Text Compression via Weighted Product of Experts", arXiv:2511.10660 (v1),
https://arxiv.org/abs/2511.10660, in Findings of the Association for Computational Linguistics:
EMNLP 2025, pp. 2076-2088 (https://doi.org/10.18653/v1/2025.findings-emnlp.110). Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Coding.DistributionMatching.ArithmeticCoding
public import Papers.arxiv_2511_10660.Defs

/-!
# Adaptive Arithmetic Coding for Autoregressive Sequence Models

This module formalizes adaptive arithmetic coding for finite-horizon autoregressive sequence
models from Section 4 ("LLM-based compressor"), Section 5.4 ("Arithmetic Coding
with wPoE"), Figure 1, and Appendix A.1 ("Detailed Introduction to Arithmetic Coding") of
*Test-Time Steering for Lossless Text Compression via Weighted Product of Experts* (Zhang et al.,
`arXiv:2511.10660v1`).

All arithmetic coding intervals, endpoints, widths, and dyadic binary codewords reuse
`InformationTheory.acWidth`, `InformationTheory.acBase`, `InformationTheory.acInterval`, and
`InformationTheory.dyadicVal` from
`PaperLib.InformationTheory.Coding.DistributionMatching.ArithmeticCoding` via the canonical step
probability adapter `AutoregressiveModel.toStepProb`.

## Main declarations

* `Papers.arxiv_2511_10660.AutoregressiveModel.toStepProb`: converts an `AutoregressiveModel
  (Fin D) n` to a sequential conditional distribution `(t : ℕ) → (Fin t → Fin D) → Fin D → ℝ`
  accepted by `InformationTheory.acWidth`, `InformationTheory.acBase`, and
  `InformationTheory.acInterval`.
* `Papers.arxiv_2511_10660.AutoregressiveModel.initModel`,
  `Papers.arxiv_2511_10660.AutoregressiveModel.seqProb_zero`, and
  `Papers.arxiv_2511_10660.AutoregressiveModel.seqProb_succ`: prefix restriction and chain-rule
  factorization of autoregressive sequence probabilities.
* `Papers.arxiv_2511_10660.acWidth_toStepProb_eq_seqProb`: exact interval-width identity
  $L(I_n(x)) = p_\theta(x_{<n+1})$.
* `Papers.arxiv_2511_10660.acInterval_toStepProb_subset_initModel`,
  `Papers.arxiv_2511_10660.acInterval_toStepProb_subset_Ico`,
  `Papers.arxiv_2511_10660.acInterval_toStepProb_pairwiseDisjoint`,
  `Papers.arxiv_2511_10660.existsUnique_mem_acInterval_toStepProb`, and
  `Papers.arxiv_2511_10660.eq_of_mem_acInterval_toStepProb`: interval refinement, $[0, 1)$
  containment, pairwise disjointness, partition, and lossless unique decodability.
* `Papers.arxiv_2511_10660.arithCodeLen`,
  `Papers.arxiv_2511_10660.exists_dyadicVal_mem_acInterval_toStepProb`,
  `Papers.arxiv_2511_10660.expectedArithCodeLength`, and
  `Papers.arxiv_2511_10660.expectedArithCodeLength_bounds`: variable-length dyadic codeword
  existence via `InformationTheory.exists_dyadicVal_mem_acInterval` and expected arithmetic code
  length bounds $H_2(p_{\mathrm{data}}) \le H_2(p_{\mathrm{data}}, p_\theta) \le L <
  H_2(p_{\mathrm{data}}, p_\theta) + 1$.
* `Papers.arxiv_2511_10660.fig1PipelineModel`, `Papers.arxiv_2511_10660.fig1TargetSeq`, and
  `Papers.arxiv_2511_10660.acInterval_fig1PipelineModel`: genuine 4-step autoregressive model
  and step-by-step arithmetic coding verification reproducing the Figure 1
  compression interval $[0.3728, 0.3820)$ for `"I, trust, in, thee"`.

## Source correspondence

* Appendix A.1 ("Detailed Introduction to Arithmetic Coding"), Section 4, and Section 5.4:
  `AutoregressiveModel.toStepProb`, `AutoregressiveModel.initModel`,
  `AutoregressiveModel.seqProb_succ`, `acWidth_toStepProb_eq_seqProb`,
  `acInterval_toStepProb_subset_initModel`, `acInterval_toStepProb_subset_Ico`,
  `acInterval_toStepProb_pairwiseDisjoint`, `existsUnique_mem_acInterval_toStepProb`,
  `eq_of_mem_acInterval_toStepProb`, `exists_dyadicVal_mem_acInterval_toStepProb`,
  `expectedArithCodeLength_bounds`.
* Section 5, Figure 1: `fig1PipelineModel`, `fig1TargetSeq`,
  `acBase_fig1PipelineModel_step1`, `acBase_fig1PipelineModel_step2`,
  `acBase_fig1PipelineModel_step3`, `acBase_fig1PipelineModel_step4`,
  `acInterval_fig1PipelineModel`, `exists_dyadicVal_mem_acInterval_fig1PipelineModel`.
-/

public section

namespace Papers.arxiv_2511_10660

/-! ### Prefix Restriction and Sequential Probability Adapter -/

section Adapter

namespace AutoregressiveModel

/-- Restriction of a horizon-$(n + 1)$ autoregressive model to its first $n$ steps. -/
def initModel {α : Type*} [Fintype α] {n : ℕ} (M : AutoregressiveModel α (n + 1)) :
    AutoregressiveModel α n where
  condProb i pre a := M.condProb i.castSucc pre a
  condProb_pos i pre a := M.condProb_pos i.castSucc pre a
  sum_condProb i pre := M.sum_condProb i.castSucc pre

@[simp, grind =]
theorem initModel_condProb {α : Type*} [Fintype α] {n : ℕ}
    (M : AutoregressiveModel α (n + 1)) (i : Fin n) (pre : Fin i.val → α) (a : α) :
    M.initModel.condProb i pre a = M.condProb i.castSucc pre a := by
  rfl

@[simp, grind =]
theorem seqProb_zero {α : Type*} [Fintype α] (M : AutoregressiveModel α 0) (x : Fin 0 → α) :
    M.seqProb x = 1 := by
  simp [seqProb_def]

/-- **Autoregressive Chain Rule Step Factorization**: for a horizon-$(n + 1)$ autoregressive model
$M$ and sequence $x : \mathrm{Fin}\,(n + 1) \to \alpha$, the joint probability $p_\theta(x_{<n+2})$
factors into `M.initModel.seqProb (Fin.init x)` times `M.condProb (Fin.last n) (Fin.init x) ...`. -/
theorem seqProb_succ {α : Type*} [Fintype α] {n : ℕ}
    (M : AutoregressiveModel α (n + 1)) (x : Fin (n + 1) → α) :
    M.seqProb x =
      M.initModel.seqProb (Fin.init x) *
        M.condProb (Fin.last n) (Fin.init x) (x (Fin.last n)) := by
  rw [seqProb_def, seqProb_def, Fin.prod_univ_castSucc]
  have hpre_cast : ∀ i : Fin n, seqPrefix i.castSucc x = seqPrefix i (Fin.init x) := by
    intro i
    ext t
    simp [seqPrefix_apply, Fin.init]
  have hpre_last : seqPrefix (Fin.last n) x = Fin.init x := by
    funext t
    rw [seqPrefix_apply, Fin.init]
    exact congrArg x (Fin.ext rfl)
  simp only [hpre_cast, hpre_last]
  rfl

/-- Canonical adapter viewing `M : AutoregressiveModel (Fin D) n` as a sequential step
probability model `(t : ℕ) → (Fin t → Fin D) → Fin D → ℝ` compatible with
`InformationTheory.acWidth`, `InformationTheory.acBase`, and `InformationTheory.acInterval`. -/
def toStepProb {D n : ℕ} (M : AutoregressiveModel (Fin D) n)
    (t : ℕ) (pre : Fin t → Fin D) (a : Fin D) : ℝ :=
  if ht : t < n then M.condProb ⟨t, ht⟩ pre a else 0

theorem toStepProb_def {D n : ℕ} (M : AutoregressiveModel (Fin D) n)
    (t : ℕ) (pre : Fin t → Fin D) (a : Fin D) :
    M.toStepProb t pre a = if ht : t < n then M.condProb ⟨t, ht⟩ pre a else 0 := by
  rfl

@[simp, grind =]
theorem toStepProb_lt {D n : ℕ} (M : AutoregressiveModel (Fin D) n)
    {t : ℕ} (ht : t < n) (pre : Fin t → Fin D) (a : Fin D) :
    M.toStepProb t pre a = M.condProb ⟨t, ht⟩ pre a := by
  simp [toStepProb_def, ht]

/-- Every step probability emitted by `M.toStepProb` for $t < n$ is strictly positive. -/
theorem toStepProb_pos {D n : ℕ} (M : AutoregressiveModel (Fin D) n)
    {t : ℕ} (ht : t < n) (pre : Fin t → Fin D) (a : Fin D) :
    0 < M.toStepProb t pre a := by
  rw [toStepProb_lt M ht]
  exact M.condProb_pos ⟨t, ht⟩ pre a

/-- Every step probability emitted by `M.toStepProb` for $t < n$ is non-negative. -/
theorem toStepProb_nonneg {D n : ℕ} (M : AutoregressiveModel (Fin D) n) :
    ∀ t < n, ∀ pre a, 0 ≤ M.toStepProb t pre a := by
  intro t ht pre a
  exact (M.toStepProb_pos ht pre a).le

/-- At every step $t < n$ and prefix, `M.toStepProb t pre` sums to $1$. -/
theorem sum_toStepProb_eq_one {D n : ℕ} (M : AutoregressiveModel (Fin D) n) :
    ∀ t < n, ∀ pre, ∑ a : Fin D, M.toStepProb t pre a = 1 := by
  intro t ht pre
  simp_rw [toStepProb_lt M ht]
  exact M.sum_condProb ⟨t, ht⟩ pre

end AutoregressiveModel

end Adapter

/-! ### Arithmetic Coding Interval Properties & Lossless Unique Decodability -/

section ArithmeticCodingProperties

/-- **Exact Arithmetic Coding Interval Length Theorem** (Appendix A.1, lines 17–19 and 33–36):
after encoding a length-$n$ sequence $x$, the width `InformationTheory.acWidth M.toStepProb x n`
of the final coding interval equals the autoregressive joint sequence probability
$p_\theta(x_{<n+1})$. -/
@[simp, grind =]
theorem acWidth_toStepProb_eq_seqProb {D n : ℕ}
    (M : AutoregressiveModel (Fin D) n) (x : Fin n → Fin D) :
    InformationTheory.acWidth M.toStepProb x n = M.seqProb x := by
  rw [InformationTheory.acWidth_eq_prod, AutoregressiveModel.seqProb_def]
  refine Finset.prod_congr rfl (fun t _ ↦ ?_)
  have hpre : (fun j : Fin t.1 ↦ x ⟨j.1, Nat.lt_trans j.2 t.2⟩) = seqPrefix t x := by
    funext j
    rw [seqPrefix_apply]
    exact congrArg x (Fin.ext rfl)
  rw [M.toStepProb_lt t.2, hpre]

/-- The widths of the final arithmetic coding intervals over all sequences
$x \in (\mathrm{Fin}\,D)^n$ sum to $1$. -/
theorem sum_acWidth_toStepProb_eq_one {D n : ℕ}
    (M : AutoregressiveModel (Fin D) n) :
    ∑ x : Fin n → Fin D, InformationTheory.acWidth M.toStepProb x n = 1 := by
  simp_rw [acWidth_toStepProb_eq_seqProb]
  exact M.sum_seqProb_eq_one

/-- The final arithmetic coding interval width of any sequence under `M.toStepProb` is strictly
positive. -/
theorem acWidth_toStepProb_pos {D n : ℕ}
    (M : AutoregressiveModel (Fin D) n) (x : Fin n → Fin D) :
    0 < InformationTheory.acWidth M.toStepProb x n := by
  rw [acWidth_toStepProb_eq_seqProb]
  exact M.seqProb_pos x

/-- The final arithmetic coding interval `[l_n, u_n)` is nonempty for every sequence $x$, ensuring
the existence of a valid real code $\lambda \in [l_n, u_n)$ (Appendix A.1, lines 5 and 35–37). -/
theorem nonempty_acInterval_toStepProb {D n : ℕ}
    (M : AutoregressiveModel (Fin D) n) (x : Fin n → Fin D) :
    (InformationTheory.acInterval M.toStepProb x).Nonempty := by
  rw [InformationTheory.acInterval_def, Set.nonempty_Ico]
  linarith [acWidth_toStepProb_pos M x]

/-- Prefix refinement helper: for $t \le n$, `acWidth` agrees between `M` and `M.initModel`. -/
private lemma acWidth_toStepProb_initModel {D n : ℕ}
    (M : AutoregressiveModel (Fin D) (n + 1)) (x : Fin (n + 1) → Fin D)
    {t : ℕ} (ht : t ≤ n) :
    InformationTheory.acWidth M.toStepProb x t =
      InformationTheory.acWidth M.initModel.toStepProb (Fin.init x) t := by
  induction t with
  | zero => simp
  | succ t ih =>
      have htn : t < n := ht
      have ht1 : t < n + 1 := Nat.lt_succ_of_lt htn
      rw [InformationTheory.acWidth_succ M.toStepProb x ht1,
        InformationTheory.acWidth_succ M.initModel.toStepProb (Fin.init x) htn, ih htn.le,
        M.toStepProb_lt ht1, M.initModel.toStepProb_lt htn, M.initModel_condProb]
      rfl

/-- Prefix refinement helper: for $t \le n$, `acBase` agrees between `M` and `M.initModel`. -/
private lemma acBase_toStepProb_initModel {D n : ℕ}
    (M : AutoregressiveModel (Fin D) (n + 1)) (x : Fin (n + 1) → Fin D)
    {t : ℕ} (ht : t ≤ n) :
    InformationTheory.acBase M.toStepProb x t =
      InformationTheory.acBase M.initModel.toStepProb (Fin.init x) t := by
  induction t with
  | zero => simp
  | succ t ih =>
      have htn : t < n := ht
      have ht1 : t < n + 1 := Nat.lt_succ_of_lt htn
      rw [InformationTheory.acBase_succ M.toStepProb x ht1,
        InformationTheory.acBase_succ M.initModel.toStepProb (Fin.init x) htn,
        ih htn.le, acWidth_toStepProb_initModel M x htn.le]
      congr 2
      refine Finset.sum_congr (by rfl) (fun a _ ↦ ?_)
      rw [M.toStepProb_lt ht1, M.initModel.toStepProb_lt htn, M.initModel_condProb]
      rfl

/-- **Interval Refinement Step ($I_{n+1} \subseteq I_n$)** (Appendix A.1, lines 5 and 29–35):
encoding an additional token refines the coding interval inside the prefix interval. -/
theorem acInterval_toStepProb_subset_initModel {D n : ℕ}
    (M : AutoregressiveModel (Fin D) (n + 1)) (x : Fin (n + 1) → Fin D) :
    InformationTheory.acInterval M.toStepProb x ⊆
      InformationTheory.acInterval M.initModel.toStepProb (Fin.init x) := by
  intro y hy
  rw [InformationTheory.mem_acInterval] at hy ⊢
  rw [← acBase_toStepProb_initModel M x le_rfl, ← acWidth_toStepProb_initModel M x le_rfl]
  rw [InformationTheory.acBase_succ M.toStepProb x (Nat.lt_succ_self n),
    InformationTheory.acWidth_succ M.toStepProb x (Nat.lt_succ_self n)] at hy
  have hw : 0 ≤ InformationTheory.acWidth M.toStepProb x n :=
    InformationTheory.acWidth_nonneg M.toStepProb M.toStepProb_nonneg x n
  have hsum_pre_nonneg :
      0 ≤ ∑ a ∈ Finset.univ.filter (· < x ⟨n, Nat.lt_succ_self n⟩),
        M.toStepProb n (fun j : Fin n ↦ x ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩) a :=
    Finset.sum_nonneg (fun a _ ↦ M.toStepProb_nonneg n (Nat.lt_succ_self n) _ a)
  have hle_sum :
      ∑ a ∈ Finset.univ.filter (· ≤ x ⟨n, Nat.lt_succ_self n⟩),
        M.toStepProb n (fun j : Fin n ↦ x ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩) a ≤ 1 := by
    rw [← M.sum_toStepProb_eq_one n (Nat.lt_succ_self n)
      (fun j : Fin n ↦ x ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun a _ _ ↦ M.toStepProb_nonneg n (Nat.lt_succ_self n) _ a)
  have hsplit :
      (∑ a ∈ Finset.univ.filter (· < x ⟨n, Nat.lt_succ_self n⟩),
        M.toStepProb n (fun j : Fin n ↦ x ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩) a) +
      M.toStepProb n (fun j : Fin n ↦ x ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩)
        (x ⟨n, Nat.lt_succ_self n⟩) =
      ∑ a ∈ Finset.univ.filter (· ≤ x ⟨n, Nat.lt_succ_self n⟩),
        M.toStepProb n (fun j : Fin n ↦ x ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩) a := by
    have hfilt :
        Finset.univ.filter (· ≤ x ⟨n, Nat.lt_succ_self n⟩) =
          insert (x ⟨n, Nat.lt_succ_self n⟩)
            (Finset.univ.filter (· < x ⟨n, Nat.lt_succ_self n⟩)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt
    rw [hfilt, Finset.sum_insert (by simp), add_comm]
  refine ⟨?_, ?_⟩
  · have hmul : 0 ≤ InformationTheory.acWidth M.toStepProb x n *
        ∑ a ∈ Finset.univ.filter (· < x ⟨n, Nat.lt_succ_self n⟩),
          M.toStepProb n (fun j : Fin n ↦ x ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩) a :=
      mul_nonneg hw hsum_pre_nonneg
    linarith [hy.1]
  · have hbound :
        InformationTheory.acWidth M.toStepProb x n *
            ∑ a ∈ Finset.univ.filter (· < x ⟨n, Nat.lt_succ_self n⟩),
              M.toStepProb n (fun j : Fin n ↦ x ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩) a +
          M.toStepProb n (fun j : Fin n ↦ x ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩)
            (x ⟨n, Nat.lt_succ_self n⟩) * InformationTheory.acWidth M.toStepProb x n ≤
          InformationTheory.acWidth M.toStepProb x n * 1 := by
      calc
        InformationTheory.acWidth M.toStepProb x n *
              ∑ a ∈ Finset.univ.filter (· < x ⟨n, Nat.lt_succ_self n⟩),
                M.toStepProb n (fun j : Fin n ↦ x ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩) a +
            M.toStepProb n (fun j : Fin n ↦ x ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩)
              (x ⟨n, Nat.lt_succ_self n⟩) * InformationTheory.acWidth M.toStepProb x n
          = InformationTheory.acWidth M.toStepProb x n *
              ∑ a ∈ Finset.univ.filter (· ≤ x ⟨n, Nat.lt_succ_self n⟩),
                M.toStepProb n
                  (fun j : Fin n ↦ x ⟨j.1, Nat.lt_trans j.2 (Nat.lt_succ_self n)⟩) a := by
            rw [← hsplit]; ring
        _ ≤ InformationTheory.acWidth M.toStepProb x n * 1 :=
            mul_le_mul_of_nonneg_left hle_sum hw
    linarith [hy.2]

/-- The final arithmetic coding interval $[l_n, u_n)$ is contained in $[0, 1)$
(Appendix A.1, line 5). -/
theorem acInterval_toStepProb_subset_Ico {D n : ℕ}
    (M : AutoregressiveModel (Fin D) n) (x : Fin n → Fin D) :
    InformationTheory.acInterval M.toStepProb x ⊆ Set.Ico 0 1 :=
  InformationTheory.acInterval_subset_Ico M.toStepProb M.toStepProb_nonneg M.sum_toStepProb_eq_one x

/-- **Lossless Unique Decodability (Disjointness of Coding Intervals)**: any two distinct sequences
$x \ne y$ of length $n$ map to pairwise disjoint final coding intervals
`InformationTheory.acInterval M.toStepProb x` and `InformationTheory.acInterval M.toStepProb y`. -/
theorem acInterval_toStepProb_pairwiseDisjoint {D n : ℕ}
    (M : AutoregressiveModel (Fin D) n) :
    Pairwise (Function.onFun Disjoint (InformationTheory.acInterval (N := n) M.toStepProb)) :=
  InformationTheory.acInterval_pairwiseDisjoint
    M.toStepProb M.toStepProb_nonneg M.sum_toStepProb_eq_one

/-- **Unit Interval Partition**: the coding intervals over all sequences $x \in (\mathrm{Fin}\,D)^n$
partition $[0, 1)$. -/
theorem iUnion_acInterval_toStepProb {D n : ℕ}
    (M : AutoregressiveModel (Fin D) n) :
    ⋃ x : Fin n → Fin D, InformationTheory.acInterval M.toStepProb x = Set.Ico 0 1 :=
  InformationTheory.iUnion_acInterval M.toStepProb M.toStepProb_nonneg M.sum_toStepProb_eq_one

/-- Every real code $\lambda \in [0, 1)$ lies in `InformationTheory.acInterval M.toStepProb x` for
a unique sequence $x : \mathrm{Fin}\,n \to \mathrm{Fin}\,D$. -/
theorem existsUnique_mem_acInterval_toStepProb {D n : ℕ}
    (M : AutoregressiveModel (Fin D) n) {code : ℝ} (hcode : code ∈ Set.Ico (0 : ℝ) 1) :
    ∃! x : Fin n → Fin D, code ∈ InformationTheory.acInterval M.toStepProb x :=
  InformationTheory.existsUnique_mem_acInterval
    M.toStepProb M.toStepProb_nonneg M.sum_toStepProb_eq_one hcode

/-- **Unique Decoding Corollary**: any real code $\lambda \in [0, 1)$ belonging to the final coding
intervals of two length-$n$ sequences $x$ and $y$ uniquely determines $x = y$. -/
theorem eq_of_mem_acInterval_toStepProb {D n : ℕ}
    (M : AutoregressiveModel (Fin D) n) {x y : Fin n → Fin D} {code : ℝ}
    (hx : code ∈ InformationTheory.acInterval M.toStepProb x)
    (hy : code ∈ InformationTheory.acInterval M.toStepProb y) :
    x = y := by
  by_contra hne
  exact Set.disjoint_left.mp (acInterval_toStepProb_pairwiseDisjoint M hne) hx hy

/-! ### Binary Dyadic Arithmetic Codewords & Expected Code-Length Bounds -/

/-- Variable-length binary arithmetic codeword length $\lceil -\log_2 p_\theta(x_{<n+1}) \rceil$
guaranteed to select a dyadic point in `InformationTheory.acInterval M.toStepProb x`. -/
noncomputable def arithCodeLen {D n : ℕ}
    (M : AutoregressiveModel (Fin D) n) (x : Fin n → Fin D) : ℕ :=
  ⌈-Real.logb 2 (M.seqProb x)⌉₊

theorem arithCodeLen_def {D n : ℕ}
    (M : AutoregressiveModel (Fin D) n) (x : Fin n → Fin D) :
    arithCodeLen M x = ⌈-Real.logb 2 (M.seqProb x)⌉₊ := by
  rfl

/-- **Existence of Binary Arithmetic Codeword** (Section 4, Section 5.4, Appendix A.1): for every
sequence $x \in (\mathrm{Fin}\,D)^n$, there is a binary codeword $v$ of length
`arithCodeLen M x = ⌈-Real.logb 2 (M.seqProb x)⌉₊` whose dyadic value lies in
`InformationTheory.acInterval M.toStepProb x`, derived directly from
`InformationTheory.exists_dyadicVal_mem_acInterval`. -/
theorem exists_dyadicVal_mem_acInterval_toStepProb {D n : ℕ}
    (M : AutoregressiveModel (Fin D) n) (x : Fin n → Fin D) :
    ∃ v : Fin (arithCodeLen M x) → Fin 2,
      InformationTheory.dyadicVal v ∈ InformationTheory.acInterval M.toStepProb x := by
  have h := InformationTheory.exists_dyadicVal_mem_acInterval
    M.toStepProb M.toStepProb_nonneg M.sum_toStepProb_eq_one x (acWidth_toStepProb_pos M x)
  rw [acWidth_toStepProb_eq_seqProb, ← arithCodeLen_def] at h
  simpa only [InformationTheory.mem_acInterval, acWidth_toStepProb_eq_seqProb] using h

/-- Expected binary arithmetic codeword length
$\mathbb{E}_{p_{\mathrm{data}}}[\lceil -\log_2 p_\theta(X) \rceil]$ under data distribution
$p_{\mathrm{data}}$ and autoregressive model $M$. -/
noncomputable def expectedArithCodeLength {D n : ℕ}
    (pData : (Fin n → Fin D) → ℝ) (M : AutoregressiveModel (Fin D) n) : ℝ :=
  ∑ x : Fin n → Fin D, pData x * (arithCodeLen M x : ℝ)

theorem expectedArithCodeLength_def {D n : ℕ}
    (pData : (Fin n → Fin D) → ℝ) (M : AutoregressiveModel (Fin D) n) :
    expectedArithCodeLength pData M = ∑ x : Fin n → Fin D, pData x * (arithCodeLen M x : ℝ) := by
  rfl

/-- **Arithmetic Coding Expected Code-Length Bounds** (Section 4): for any data distribution
$p_{\mathrm{data}}$ and autoregressive model $M$ on $(\mathrm{Fin}\,D)^n$, the expected dyadic
arithmetic codeword length satisfies
$$H_2(p_{\mathrm{data}}) \le H_2(p_{\mathrm{data}}, p_\theta) \le L_M <
H_2(p_{\mathrm{data}}, p_\theta) + 1 < H_2(p_{\mathrm{data}}, p_\theta) + 2.$$ -/
theorem expectedArithCodeLength_bounds {D n : ℕ}
    {pData : (Fin n → Fin D) → ℝ} (hpData : ProbabilityTheory.IsProbDist pData)
    (M : AutoregressiveModel (Fin D) n) :
    shannonEntropyBits pData ≤ crossEntropyBits pData M.seqProb ∧
      crossEntropyBits pData M.seqProb ≤ expectedArithCodeLength pData M ∧
      expectedArithCodeLength pData M < crossEntropyBits pData M.seqProb + 1 := by
  have hle_one : ∀ x : Fin n → Fin D, M.seqProb x ≤ 1 := M.isProbDist_seqProb.le_one
  have hneg_nn : ∀ x : Fin n → Fin D, 0 ≤ -Real.logb 2 (M.seqProb x) := by
    intro x
    exact neg_nonneg.mpr (Real.logb_nonpos one_lt_two (M.seqProb_pos x).le (hle_one x))
  refine ⟨shannonEntropyBits_le_crossEntropyBits hpData M.isProbDist_seqProb M.seqProb_pos, ?_, ?_⟩
  · rw [expectedArithCodeLength_def, crossEntropyBits_eq_sum_neg_logb]
    refine Finset.sum_le_sum (fun x _ ↦ ?_)
    exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (hpData.nonneg x)
  · obtain ⟨x₀, hx₀⟩ := hpData.exists_pos
    rw [expectedArithCodeLength_def]
    have hsum_lt :
        ∑ x : Fin n → Fin D, pData x * (arithCodeLen M x : ℝ) <
          ∑ x : Fin n → Fin D, pData x * (-Real.logb 2 (M.seqProb x) + 1) := by
      refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
      · exact mul_le_mul_of_nonneg_left
          (Nat.ceil_lt_add_one (hneg_nn x)).le (hpData.nonneg x)
      · exact mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one (hneg_nn x₀)) hx₀
    have hrhs :
        ∑ x : Fin n → Fin D, pData x * (-Real.logb 2 (M.seqProb x) + 1) =
          crossEntropyBits pData M.seqProb + 1 := by
      simp_rw [mul_add, mul_one, Finset.sum_add_distrib, ← crossEntropyBits_eq_sum_neg_logb,
        hpData.sum_eq_one]
    exact hsum_lt.trans_eq hrhs

end ArithmeticCodingProperties

/-! ### Genuine Figure 1 Pipeline Verification -/

section Figure1Example

/-- Step-wise categorical distributions over the ordered 3-bucket vocabulary
$\mathrm{Fin}\,3$ (`0` = tokens before target, `1` = target token, `2` = tokens after target) from
Figure 1 (`\label{fig:pipeline}`, `figs/pipeline_v7.pdf`) for the 4-token sequence
`"I", "trust", "in", "thee"`. -/
noncomputable def fig1StepDist (i : Fin 4) (a : Fin 3) : ℝ :=
  match i with
  | 0 => ![1 / 5, 3 / 10, 1 / 2] a
  | 1 => ![1 / 2, 3 / 10, 1 / 5] a
  | 2 => ![1 / 10, 1 / 2, 2 / 5] a
  | 3 => ![23 / 75, 46 / 225, 22 / 45] a

theorem fig1StepDist_pos (i : Fin 4) (a : Fin 3) : 0 < fig1StepDist i a := by
  fin_cases i <;> fin_cases a <;> norm_num [fig1StepDist]

theorem sum_fig1StepDist (i : Fin 4) : ∑ a : Fin 3, fig1StepDist i a = 1 := by
  fin_cases i <;> (simp [Fin.sum_univ_three, fig1StepDist]; norm_num)

/-- Genuine 4-step autoregressive sequence model realizing the Figure 1
next-token distributions at steps $t = 0, 1, 2, 3$. -/
noncomputable def fig1PipelineModel : AutoregressiveModel (Fin 3) 4 where
  condProb i _ a := fig1StepDist i a
  condProb_pos i _ a := fig1StepDist_pos i a
  sum_condProb i _ := sum_fig1StepDist i

@[simp]
theorem fig1PipelineModel_condProb (i : Fin 4) (pre : Fin i.val → Fin 3) (a : Fin 3) :
    fig1PipelineModel.condProb i pre a = fig1StepDist i a := by
  rfl

/-- Target 4-token sequence `"I", "trust", "in", "thee"` represented by the middle bucket `1` at
each step. -/
def fig1TargetSeq : Fin 4 → Fin 3 := fun _ ↦ 1

@[simp]
theorem fig1TargetSeq_apply (i : Fin 4) : fig1TargetSeq i = 1 := by
  rfl

private lemma filter_lt_one_fin3 :
    (Finset.univ.filter (· < (1 : Fin 3))) = ({0} : Finset (Fin 3)) := by
  decide

/-- Step 1 of Figure 1 (`"I"`): interval `[0.2, 0.5)` (`[1/5, 1/2)`), width `0.3`. -/
theorem acBase_fig1PipelineModel_step1 :
    InformationTheory.acBase fig1PipelineModel.toStepProb fig1TargetSeq 1 = 1 / 5 ∧
      InformationTheory.acWidth fig1PipelineModel.toStepProb fig1TargetSeq 1 = 3 / 10 := by
  constructor
  · rw [InformationTheory.acBase_succ _ _ (by decide : 0 < 4), InformationTheory.acBase_zero,
      InformationTheory.acWidth_zero, fig1TargetSeq_apply, filter_lt_one_fin3, Finset.sum_singleton,
      fig1PipelineModel.toStepProb_lt (by decide : 0 < 4), fig1PipelineModel_condProb]
    norm_num [fig1StepDist]
  · rw [InformationTheory.acWidth_succ _ _ (by decide : 0 < 4), InformationTheory.acWidth_zero,
      fig1PipelineModel.toStepProb_lt (by decide : 0 < 4), fig1PipelineModel_condProb,
      fig1TargetSeq_apply]
    norm_num [fig1StepDist]

/-- Step 2 of Figure 1 (`"trust"`): interval `[0.35, 0.44)` (`[7/20, 11/25)`), width `0.09`. -/
theorem acBase_fig1PipelineModel_step2 :
    InformationTheory.acBase fig1PipelineModel.toStepProb fig1TargetSeq 2 = 7 / 20 ∧
      InformationTheory.acWidth fig1PipelineModel.toStepProb fig1TargetSeq 2 = 9 / 100 := by
  have h1 := acBase_fig1PipelineModel_step1
  constructor
  · rw [InformationTheory.acBase_succ _ _ (by decide : 1 < 4), h1.1, h1.2, fig1TargetSeq_apply,
      filter_lt_one_fin3, Finset.sum_singleton,
      fig1PipelineModel.toStepProb_lt (by decide : 1 < 4), fig1PipelineModel_condProb]
    norm_num [fig1StepDist]
  · rw [InformationTheory.acWidth_succ _ _ (by decide : 1 < 4), h1.2,
      fig1PipelineModel.toStepProb_lt (by decide : 1 < 4), fig1PipelineModel_condProb,
      fig1TargetSeq_apply]
    norm_num [fig1StepDist]

/-- Step 3 of Figure 1 (`"in"`): interval `[0.359, 0.404)` (`[359/1000, 101/250)`), width
`0.045`. -/
theorem acBase_fig1PipelineModel_step3 :
    InformationTheory.acBase fig1PipelineModel.toStepProb fig1TargetSeq 3 = 359 / 1000 ∧
      InformationTheory.acWidth fig1PipelineModel.toStepProb fig1TargetSeq 3 = 9 / 200 := by
  have h2 := acBase_fig1PipelineModel_step2
  constructor
  · rw [InformationTheory.acBase_succ _ _ (by decide : 2 < 4), h2.1, h2.2, fig1TargetSeq_apply,
      filter_lt_one_fin3, Finset.sum_singleton,
      fig1PipelineModel.toStepProb_lt (by decide : 2 < 4), fig1PipelineModel_condProb]
    norm_num [fig1StepDist]
  · rw [InformationTheory.acWidth_succ _ _ (by decide : 2 < 4), h2.2,
      fig1PipelineModel.toStepProb_lt (by decide : 2 < 4), fig1PipelineModel_condProb,
      fig1TargetSeq_apply]
    norm_num [fig1StepDist]

/-- Step 4 of Figure 1 (`"thee"`): interval `[0.3728, 0.3820)` (`[3728/10000, 3820/10000)`),
width `0.0092 = 23 / 2500`. -/
theorem acBase_fig1PipelineModel_step4 :
    InformationTheory.acBase fig1PipelineModel.toStepProb fig1TargetSeq 4 = 3728 / 10000 ∧
      InformationTheory.acWidth fig1PipelineModel.toStepProb fig1TargetSeq 4 = 23 / 2500 := by
  have h3 := acBase_fig1PipelineModel_step3
  constructor
  · rw [InformationTheory.acBase_succ _ _ (by decide : 3 < 4), h3.1, h3.2, fig1TargetSeq_apply,
      filter_lt_one_fin3, Finset.sum_singleton,
      fig1PipelineModel.toStepProb_lt (by decide : 3 < 4), fig1PipelineModel_condProb]
    norm_num [fig1StepDist]
  · rw [InformationTheory.acWidth_succ _ _ (by decide : 3 < 4), h3.2,
      fig1PipelineModel.toStepProb_lt (by decide : 3 < 4), fig1PipelineModel_condProb,
      fig1TargetSeq_apply]
    norm_num [fig1StepDist]

/-- **Figure 1 Final Coding Interval Theorem**: encoding `fig1TargetSeq`
under `fig1PipelineModel` via `InformationTheory.acInterval` yields exact interval
`[0.3728, 0.3820)` of probability width `23 / 2500 = 0.0092` inside `[0, 1)`. -/
theorem acInterval_fig1PipelineModel :
    InformationTheory.acInterval fig1PipelineModel.toStepProb fig1TargetSeq =
      Set.Ico (3728 / 10000 : ℝ) (3820 / 10000) ∧
    fig1PipelineModel.seqProb fig1TargetSeq = 23 / 2500 := by
  have h4 := acBase_fig1PipelineModel_step4
  refine ⟨?_, ?_⟩
  · rw [InformationTheory.acInterval_def, h4.1, h4.2]
    norm_num
  · rw [← acWidth_toStepProb_eq_seqProb, h4.2]

/-- Binary dyadic codeword existence inside the Figure 1 interval `[0.3728, 0.3820)`. -/
theorem exists_dyadicVal_mem_acInterval_fig1PipelineModel :
    ∃ v : Fin (arithCodeLen fig1PipelineModel fig1TargetSeq) → Fin 2,
      InformationTheory.dyadicVal v ∈ Set.Ico (3728 / 10000 : ℝ) (3820 / 10000) := by
  have h := exists_dyadicVal_mem_acInterval_toStepProb fig1PipelineModel fig1TargetSeq
  rwa [acInterval_fig1PipelineModel.1] at h

end Figure1Example

end Papers.arxiv_2511_10660
