module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Shiliaev, "On Unconditionality and
   Higher-Order Schreier Unconditionality", arXiv:2510.02783, https://arxiv.org/abs/2510.02783.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02783.SchreierBlockWeights
public import Papers.arxiv_2510_02783.FamilyBases
public import PaperLib.Analysis.GreedyBasis.Characterizations

/-!
# Beanland–Chu Counterexample for Fixed-Order Schreier Levels

Formalizes the fixed-order Schreier unconditionality counterexample from Lemma 1.3(2)
(`main.tex:239`, citing Beanland and Chu, *Canad. J. Math.* **76** (2024), Theorem 1.11): for every
countable ordinal $\alpha < \omega_1$, there exists a Banach space with a normalized Markushevich
basis that is $S_{\alpha + n}$-unconditional for every $n \in \mathbb{N}$, yet is neither
unconditional nor greedy.

## Main declarations

- `exists_basis_schreierSucc_not_unconditional`: normalized Markushevich basis of a Banach space
  that is $S_{\alpha + n}$-unconditional for all $n \in \mathbb{N}$ yet neither unconditional nor
  greedy (`main.tex:239`).

## Source correspondence

- `main.tex:235-241` (`\cite[Theorem 1.11]{Chu_1}`):
  `exists_basis_schreierSucc_not_unconditional`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function Set
open scoped ENNReal Ordinal Topology

namespace Papers.arxiv_2510_02783

section CounterexampleSpace

private lemma add_nat_lt_omega1 {α : Ordinal.{0}} (hα : α < ω₁) (k : ℕ) :
    α + (k : Ordinal.{0}) < ω₁ := by
  rw [← Cardinal.ord_aleph 1, Cardinal.lt_ord] at hα ⊢
  rw [Ordinal.card_add]
  exact Cardinal.add_lt_of_lt (Cardinal.aleph0_le_aleph 1) hα (by simp)

private noncomputable def stepBlock (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (M k : ℕ) : Σ L₁ L₂ : ℕ, Fin (L₁ + L₂) → ℝ :=
  let hγ : α + (k : Ordinal.{0}) < ω₁ := add_nat_lt_omega1 hα k
  let D : ℕ := (k + 1) ^ 2
  let h1 := exists_schreier_block_weights sys hγ M D
  let L₁ := h1.choose
  let w₁ := h1.choose_spec.choose
  let h2 := exists_schreier_block_weights sys hγ (M + L₁) D
  let L₂ := h2.choose
  let w₂ := h2.choose_spec.choose
  let c₁ : ℝ := (k : ℝ) / ((k : ℝ) + 1)
  let c₂ : ℝ := 1 / ((k : ℝ) + 1)
  ⟨L₁, L₂, Fin.addCases (fun i ↦ c₁ * w₁ i) (fun j ↦ c₂ * w₂ j)⟩

private noncomputable def blockRec (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) :
    ℕ → ℕ × (Σ L₁ L₂ : ℕ, Fin (L₁ + L₂) → ℝ)
  | 0 => ⟨0, stepBlock sys hα 0 0⟩
  | k + 1 =>
    let prev := blockRec sys hα k
    let M' := prev.1 + (prev.2.1 + prev.2.2.1)
    ⟨M', stepBlock sys hα M' (k + 1)⟩

private noncomputable def blockStart (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) : ℕ :=
  (blockRec sys hα k).1

private noncomputable def blockL₁ (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) : ℕ :=
  (blockRec sys hα k).2.1

private noncomputable def blockL₂ (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) : ℕ :=
  (blockRec sys hα k).2.2.1

private noncomputable def blockLen (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) : ℕ :=
  blockL₁ sys hα k + blockL₂ sys hα k

private noncomputable def blockWeight (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) : Fin (blockLen sys hα k) → ℝ :=
  (blockRec sys hα k).2.2.2

private lemma blockStart_zero (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) :
    blockStart sys hα 0 = 0 := rfl

private lemma blockStart_succ (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) (k : ℕ) :
    blockStart sys hα (k + 1) = blockStart sys hα k + blockLen sys hα k := rfl

private lemma one_le_blockL₁ (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) (k : ℕ) :
    1 ≤ blockL₁ sys hα k := by
  cases k with
  | zero =>
    exact (exists_schreier_block_weights sys (add_nat_lt_omega1 hα 0) 0
      ((0 + 1) ^ 2)).choose_spec.choose_spec.1
  | succ k =>
    let M' := (blockRec sys hα k).1 + ((blockRec sys hα k).2.1 + (blockRec sys hα k).2.2.1)
    exact (exists_schreier_block_weights sys (add_nat_lt_omega1 hα (k + 1)) M'
      (((k + 1) + 1) ^ 2)).choose_spec.choose_spec.1

private lemma one_le_blockL₂ (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) (k : ℕ) :
    1 ≤ blockL₂ sys hα k := by
  cases k with
  | zero =>
    let h1 := exists_schreier_block_weights sys (add_nat_lt_omega1 hα 0) 0 ((0 + 1) ^ 2)
    exact (exists_schreier_block_weights sys (add_nat_lt_omega1 hα 0) (0 + h1.choose)
      ((0 + 1) ^ 2)).choose_spec.choose_spec.1
  | succ k =>
    let M' := (blockRec sys hα k).1 + ((blockRec sys hα k).2.1 + (blockRec sys hα k).2.2.1)
    let h1 := exists_schreier_block_weights sys (add_nat_lt_omega1 hα (k + 1)) M'
      (((k + 1) + 1) ^ 2)
    exact (exists_schreier_block_weights sys (add_nat_lt_omega1 hα (k + 1)) (M' + h1.choose)
      (((k + 1) + 1) ^ 2)).choose_spec.choose_spec.1

private lemma two_le_blockLen (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) (k : ℕ) :
    2 ≤ blockLen sys hα k := by
  have h1 := one_le_blockL₁ sys hα k
  have h2 := one_le_blockL₂ sys hα k
  dsimp only [blockLen]
  omega

private lemma blockStart_strictMono (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) :
    StrictMono (blockStart sys hα) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  rw [blockStart_succ]
  have hlen := two_le_blockLen sys hα k
  omega

private lemma blockWeight_spec (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) (k : ℕ) :
    (∀ i, 0 ≤ blockWeight sys hα k i) ∧
    (∑ i, blockWeight sys hα k i = 1) ∧
    (∀ E ∈ SchreierFamily sys (α + k),
      ∑ i : Fin (blockLen sys hα k),
        (if blockStart sys hα k + i.1 ∈ E then blockWeight sys hα k i else 0) ≤
        1 / ((((k + 1) ^ 2 : ℕ) : ℝ) + 1)) ∧
    (∑ j : Fin (blockL₂ sys hα k),
      blockWeight sys hα k (Fin.natAdd (blockL₁ sys hα k) j) = 1 / ((k : ℝ) + 1)) := by
  have hstep : ∀ M : ℕ,
      let sb := stepBlock sys hα M k
      (∀ i, 0 ≤ sb.2.2 i) ∧
      (∑ i, sb.2.2 i = 1) ∧
      (∀ E ∈ SchreierFamily sys (α + k),
        ∑ i : Fin (sb.1 + sb.2.1), (if M + i.1 ∈ E then sb.2.2 i else 0) ≤
          1 / ((((k + 1) ^ 2 : ℕ) : ℝ) + 1)) ∧
      (∑ j : Fin sb.2.1, sb.2.2 (Fin.natAdd sb.1 j) = 1 / ((k : ℝ) + 1)) := by
    intro M
    dsimp only [stepBlock]
    set hγ : α + (k : Ordinal.{0}) < ω₁ := add_nat_lt_omega1 hα k
    set D : ℕ := (k + 1) ^ 2
    set h1 := exists_schreier_block_weights sys hγ M D
    set h2 := exists_schreier_block_weights sys hγ (M + h1.choose) D
    have hw1 := h1.choose_spec.choose_spec
    have hw2 := h2.choose_spec.choose_spec
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hc1_nn : 0 ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
    have hc2_nn : 0 ≤ 1 / ((k : ℝ) + 1) := by positivity
    have hc_sum : (k : ℝ) / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) = 1 := by
      field_simp [hk_pos.ne']
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i
      refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
      · simp only [Fin.addCases_left]; exact mul_nonneg hc1_nn (hw1.2.1 j)
      · simp only [Fin.addCases_right]; exact mul_nonneg hc2_nn (hw2.2.1 j)
    · rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, ← Finset.mul_sum, hw1.2.2.1, hw2.2.2.1,
        mul_one]
      exact hc_sum
    · intro E hE
      rw [Fin.sum_univ_add]
      simp only [Fin.addCases_left, Fin.addCases_right, Fin.val_castAdd, Fin.val_natAdd]
      have hleft : (∑ i : Fin h1.choose,
          if M + i.1 ∈ E then ((k : ℝ) / ((k : ℝ) + 1)) * h1.choose_spec.choose i else 0) =
          ((k : ℝ) / ((k : ℝ) + 1)) *
            (∑ i : Fin h1.choose, if M + i.1 ∈ E then h1.choose_spec.choose i else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs <;> simp
      have hright : (∑ j : Fin h2.choose,
          if M + (h1.choose + j.1) ∈ E then
            (1 / ((k : ℝ) + 1)) * h2.choose_spec.choose j
          else 0) =
          (1 / ((k : ℝ) + 1)) *
            (∑ j : Fin h2.choose,
              if (M + h1.choose) + j.1 ∈ E then h2.choose_spec.choose j else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hidx : M + (h1.choose + j.1) = (M + h1.choose) + j.1 := by omega
        rw [hidx]
        split_ifs <;> simp
      rw [hleft, hright]
      have hb1 := hw1.2.2.2 E hE
      have hb2 := hw2.2.2.2 E hE
      calc ((k : ℝ) / ((k : ℝ) + 1)) *
              (∑ i : Fin h1.choose, if M + i.1 ∈ E then h1.choose_spec.choose i else 0) +
            (1 / ((k : ℝ) + 1)) *
              (∑ j : Fin h2.choose,
                if (M + h1.choose) + j.1 ∈ E then h2.choose_spec.choose j else 0)
          ≤ ((k : ℝ) / ((k : ℝ) + 1)) * (1 / ((D : ℝ) + 1)) +
              (1 / ((k : ℝ) + 1)) * (1 / ((D : ℝ) + 1)) := by gcongr
        _ = ((k : ℝ) / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1)) * (1 / ((D : ℝ) + 1)) := by ring
        _ = 1 / ((D : ℝ) + 1) := by rw [hc_sum, one_mul]
    · simp only [Fin.addCases_right, ← Finset.mul_sum, hw2.2.2.1, mul_one]
  cases k with
  | zero => exact hstep 0
  | succ k =>
    let prev := blockRec sys hα k
    exact hstep (prev.1 + (prev.2.1 + prev.2.2.1))

private lemma exists_block_range (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (n : ℕ) : ∃ k : ℕ, blockStart sys hα k ≤ n ∧ n < blockStart sys hα (k + 1) := by
  induction n with
  | zero =>
    refine ⟨0, by simp [blockStart_zero], ?_⟩
    rw [blockStart_succ, blockStart_zero]
    have hlen := two_le_blockLen sys hα 0
    omega
  | succ n ih =>
    obtain ⟨k, hk1, hk2⟩ := ih
    by_cases hlt : n + 1 < blockStart sys hα (k + 1)
    · exact ⟨k, by omega, hlt⟩
    · refine ⟨k + 1, by omega, ?_⟩
      rw [blockStart_succ (k := k + 1)]
      have hlen := two_le_blockLen sys hα (k + 1)
      omega

private noncomputable def toBlockSigma (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (n : ℕ) : Σ k : ℕ, Fin (blockLen sys hα k) := by
  classical
  have hk := Nat.find_spec (exists_block_range sys hα n)
  set k := Nat.find (exists_block_range sys hα n)
  have hk1 : blockStart sys hα k ≤ n := hk.1
  have hk2 : n < blockStart sys hα (k + 1) := hk.2
  have hlen : blockStart sys hα (k + 1) = blockStart sys hα k + blockLen sys hα k :=
    blockStart_succ sys hα k
  exact ⟨k, ⟨n - blockStart sys hα k, by omega⟩⟩

private noncomputable def ofBlockSigma (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (p : Σ k : ℕ, Fin (blockLen sys hα k)) : ℕ :=
  blockStart sys hα p.1 + p.2.1

private lemma ofBlockSigma_toBlockSigma (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (n : ℕ) : ofBlockSigma sys hα (toBlockSigma sys hα n) = n := by
  classical
  dsimp only [ofBlockSigma, toBlockSigma]
  have hk := (Nat.find_spec (exists_block_range sys hα n)).1
  omega

private lemma toBlockSigma_ofBlockSigma (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (p : Σ k : ℕ, Fin (blockLen sys hα k)) : toBlockSigma sys hα (ofBlockSigma sys hα p) = p := by
  classical
  rcases p with ⟨k0, i0⟩
  dsimp only [toBlockSigma, ofBlockSigma]
  have hk := Nat.find_spec (exists_block_range sys hα (blockStart sys hα k0 + i0.1))
  have hk1 : blockStart sys hα (Nat.find (exists_block_range sys hα
      (blockStart sys hα k0 + i0.1))) ≤ blockStart sys hα k0 + i0.1 := hk.1
  have hk2 : blockStart sys hα k0 + i0.1 < blockStart sys hα (Nat.find (exists_block_range sys hα
      (blockStart sys hα k0 + i0.1)) + 1) := hk.2
  have hk_eq : Nat.find (exists_block_range sys hα (blockStart sys hα k0 + i0.1)) = k0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : Nat.find (exists_block_range sys hα (blockStart sys hα k0 + i0.1)) + 1 ≤ k0 :=
        hlt
      have hmono := (blockStart_strictMono sys hα).monotone hle
      omega
    · have hle : k0 + 1 ≤ Nat.find (exists_block_range sys hα (blockStart sys hα k0 + i0.1)) :=
        hgt
      have hmono := (blockStart_strictMono sys hα).monotone hle
      rw [blockStart_succ] at hmono
      have hlt2 := i0.2
      omega
  refine Sigma.ext hk_eq ?_
  dsimp only
  rw [Fin.heq_ext_iff (congrArg (blockLen sys hα) hk_eq)]
  dsimp only
  have hstart_eq := congrArg (blockStart sys hα) hk_eq
  omega

private noncomputable def blockIndexEquiv (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) :
    ℕ ≃ Σ k : ℕ, Fin (blockLen sys hα k) where
  toFun := toBlockSigma sys hα
  invFun := ofBlockSigma sys hα
  left_inv := ofBlockSigma_toBlockSigma sys hα
  right_inv := toBlockSigma_ofBlockSigma sys hα

@[ext]
private structure BlockVec (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) (k : ℕ) where
  val : Fin (blockLen sys hα k) → ℝ

private noncomputable instance instAddCommGroupBlockVec (sys : ApproxSystem) {α : Ordinal.{0}}
    (hα : α < ω₁) (k : ℕ) : AddCommGroup (BlockVec sys hα k) where
  add u v := ⟨u.val + v.val⟩
  zero := ⟨0⟩
  neg u := ⟨-u.val⟩
  sub u v := ⟨u.val - v.val⟩
  nsmul n u := ⟨n • u.val⟩
  zsmul n u := ⟨n • u.val⟩
  add_assoc u v w := by ext i; exact add_assoc _ _ _
  zero_add u := by ext i; exact zero_add _
  add_zero u := by ext i; exact add_zero _
  nsmul_zero u := by ext i; exact zero_nsmul _
  nsmul_succ n u := by ext i; exact succ_nsmul _ _
  zsmul_zero' u := by ext i; exact zero_zsmul _
  zsmul_succ' n u := by ext i; exact congrFun (SubNegMonoid.zsmul_succ' n u.val) i
  zsmul_neg' n u := by ext i; exact congrFun (SubNegMonoid.zsmul_neg' n u.val) i
  neg_add_cancel u := by ext i; exact neg_add_cancel _
  add_comm u v := by ext i; exact add_comm _ _
  sub_eq_add_neg u v := by ext i; exact sub_eq_add_neg _ _

private noncomputable instance instModuleBlockVec (sys : ApproxSystem) {α : Ordinal.{0}}
    (hα : α < ω₁) (k : ℕ) : Module ℝ (BlockVec sys hα k) where
  smul c u := ⟨c • u.val⟩
  one_smul u := by ext i; exact one_smul ℝ (u.val i)
  mul_smul a b u := by ext i; exact mul_smul a b (u.val i)
  smul_zero a := by ext i; exact smul_zero a
  smul_add a u v := by ext i; exact smul_add a (u.val i) (v.val i)
  add_smul a b u := by ext i; exact add_smul a b (u.val i)
  zero_smul u := by ext i; exact zero_smul ℝ (u.val i)

private noncomputable def blockSchreierSet (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) (u : BlockVec sys hα k) : Set ℝ :=
  {r : ℝ | ∃ E ∈ SchreierFamily sys (α + k),
    r = ∑ i : Fin (blockLen sys hα k),
      if blockStart sys hα k + i.1 ∈ E then blockWeight sys hα k i * |u.val i| else 0}

private lemma blockSchreierSet_nonempty (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) (u : BlockVec sys hα k) : (blockSchreierSet sys hα k u).Nonempty :=
  ⟨0, ∅, empty_mem_schreierFamily sys _, by simp⟩

private lemma blockSchreierSet_bddAbove (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) (u : BlockVec sys hα k) : BddAbove (blockSchreierSet sys hα k u) := by
  refine ⟨‖u.val‖, ?_⟩
  rintro _ ⟨E, _, rfl⟩
  have hw_nn := (blockWeight_spec sys hα k).1
  have hw_sum := (blockWeight_spec sys hα k).2.1
  calc ∑ i : Fin (blockLen sys hα k),
          (if blockStart sys hα k + i.1 ∈ E then blockWeight sys hα k i * |u.val i| else 0)
      ≤ ∑ i : Fin (blockLen sys hα k), blockWeight sys hα k i * ‖u.val‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u.val i) (hw_nn i)
        · exact mul_nonneg (hw_nn i) (norm_nonneg _)
    _ = (∑ i : Fin (blockLen sys hα k), blockWeight sys hα k i) * ‖u.val‖ :=
        (Finset.sum_mul _ _ _).symm
    _ = ‖u.val‖ := by rw [hw_sum, one_mul]

private noncomputable def blockNorm (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) (u : BlockVec sys hα k) : ℝ :=
  max ‖u.val‖
    (max (((k + 1 : ℝ) ^ 2) * |∑ i, blockWeight sys hα k i * u.val i|)
      (((k + 1 : ℝ) ^ 2) * sSup (blockSchreierSet sys hα k u)))

private lemma blockNorm_zero (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) (k : ℕ) :
    blockNorm sys hα k 0 = 0 := by
  have hval : (0 : BlockVec sys hα k).val = 0 := rfl
  have hsup : sSup (blockSchreierSet sys hα k 0) = 0 := by
    apply le_antisymm
    · refine csSup_le (blockSchreierSet_nonempty sys hα k 0) ?_
      rintro _ ⟨_, _, rfl⟩
      simp [hval]
    · exact le_csSup (blockSchreierSet_bddAbove sys hα k 0)
        ⟨∅, empty_mem_schreierFamily sys _, by simp⟩
  simp [blockNorm, hval, hsup]

private lemma blockNorm_neg (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) (u : BlockVec sys hα k) : blockNorm sys hα k (-u) = blockNorm sys hα k u := by
  have hval : (-u).val = -u.val := rfl
  have hset : blockSchreierSet sys hα k (-u) = blockSchreierSet sys hα k u := by
    ext r
    simp [blockSchreierSet, hval]
  simp [blockNorm, hval, hset]

private lemma blockNorm_add_le (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) (u v : BlockVec sys hα k) :
    blockNorm sys hα k (u + v) ≤ blockNorm sys hα k u + blockNorm sys hα k v := by
  have hval : (u + v).val = u.val + v.val := rfl
  have hc_nn : 0 ≤ (k + 1 : ℝ) ^ 2 := by positivity
  have hw_nn := (blockWeight_spec sys hα k).1
  refine max_le ?_ (max_le ?_ ?_)
  · rw [hval]
    exact (norm_add_le u.val v.val).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · have hsum_tri : |∑ i, blockWeight sys hα k i * (u + v).val i| ≤
        |∑ i, blockWeight sys hα k i * u.val i| + |∑ i, blockWeight sys hα k i * v.val i| := by
      have heq : (∑ i, blockWeight sys hα k i * (u + v).val i) =
          (∑ i, blockWeight sys hα k i * u.val i) + (∑ i, blockWeight sys hα k i * v.val i) := by
        simp [hval, mul_add, Finset.sum_add_distrib]
      rw [heq]
      exact abs_add_le _ _
    calc ((k + 1 : ℝ) ^ 2) * |∑ i, blockWeight sys hα k i * (u + v).val i|
        ≤ ((k + 1 : ℝ) ^ 2) *
            (|∑ i, blockWeight sys hα k i * u.val i| + |∑ i, blockWeight sys hα k i * v.val i|) :=
          mul_le_mul_of_nonneg_left hsum_tri hc_nn
      _ = ((k + 1 : ℝ) ^ 2) * |∑ i, blockWeight sys hα k i * u.val i| +
            ((k + 1 : ℝ) ^ 2) * |∑ i, blockWeight sys hα k i * v.val i| := by ring
      _ ≤ blockNorm sys hα k u + blockNorm sys hα k v :=
          add_le_add (le_max_of_le_right (le_max_left _ _))
            (le_max_of_le_right (le_max_left _ _))
  · have hsup_le : sSup (blockSchreierSet sys hα k (u + v)) ≤
        sSup (blockSchreierSet sys hα k u) + sSup (blockSchreierSet sys hα k v) := by
      refine csSup_le (blockSchreierSet_nonempty sys hα k (u + v)) ?_
      rintro _ ⟨E, hE, rfl⟩
      have hpt : (∑ i : Fin (blockLen sys hα k),
          if blockStart sys hα k + i.1 ∈ E then blockWeight sys hα k i * |(u + v).val i| else 0) ≤
          (∑ i : Fin (blockLen sys hα k),
            if blockStart sys hα k + i.1 ∈ E then blockWeight sys hα k i * |u.val i| else 0) +
          (∑ i : Fin (blockLen sys hα k),
            if blockStart sys hα k + i.1 ∈ E then blockWeight sys hα k i * |v.val i| else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs
        · have habs : |(u + v).val i| ≤ |u.val i| + |v.val i| := abs_add_le (u.val i) (v.val i)
          calc blockWeight sys hα k i * |(u + v).val i|
              ≤ blockWeight sys hα k i * (|u.val i| + |v.val i|) :=
                mul_le_mul_of_nonneg_left habs (hw_nn i)
            _ = blockWeight sys hα k i * |u.val i| + blockWeight sys hα k i * |v.val i| := by ring
        · simp
      exact hpt.trans (add_le_add
        (le_csSup (blockSchreierSet_bddAbove sys hα k u) ⟨E, hE, rfl⟩)
        (le_csSup (blockSchreierSet_bddAbove sys hα k v) ⟨E, hE, rfl⟩))
    calc ((k + 1 : ℝ) ^ 2) * sSup (blockSchreierSet sys hα k (u + v))
        ≤ ((k + 1 : ℝ) ^ 2) *
            (sSup (blockSchreierSet sys hα k u) + sSup (blockSchreierSet sys hα k v)) :=
          mul_le_mul_of_nonneg_left hsup_le hc_nn
      _ = ((k + 1 : ℝ) ^ 2) * sSup (blockSchreierSet sys hα k u) +
            ((k + 1 : ℝ) ^ 2) * sSup (blockSchreierSet sys hα k v) := by ring
      _ ≤ blockNorm sys hα k u + blockNorm sys hα k v :=
          add_le_add (le_max_of_le_right (le_max_right _ _))
            (le_max_of_le_right (le_max_right _ _))

private lemma blockNorm_smul_le (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) (c : ℝ) (u : BlockVec sys hα k) :
    blockNorm sys hα k (c • u) ≤ |c| * blockNorm sys hα k u := by
  have hval : (c • u).val = c • u.val := rfl
  have hc2_nn : 0 ≤ (k + 1 : ℝ) ^ 2 := by positivity
  refine max_le ?_ (max_le ?_ ?_)
  · rw [hval, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (abs_nonneg c)
  · have hsum : |∑ i, blockWeight sys hα k i * (c • u).val i| =
        |c| * |∑ i, blockWeight sys hα k i * u.val i| := by
      have heq : (∑ i, blockWeight sys hα k i * (c • u).val i) =
          c * (∑ i, blockWeight sys hα k i * u.val i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [hval, smul_eq_mul]
        ring
      rw [heq, abs_mul]
    calc ((k + 1 : ℝ) ^ 2) * |∑ i, blockWeight sys hα k i * (c • u).val i|
        = |c| * (((k + 1 : ℝ) ^ 2) * |∑ i, blockWeight sys hα k i * u.val i|) := by
          rw [hsum]; ring
      _ ≤ |c| * blockNorm sys hα k u :=
          mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_left _ _)) (abs_nonneg c)
  · have hsup : sSup (blockSchreierSet sys hα k (c • u)) ≤
        |c| * sSup (blockSchreierSet sys hα k u) := by
      refine csSup_le (blockSchreierSet_nonempty sys hα k (c • u)) ?_
      rintro _ ⟨E, hE, rfl⟩
      have heq : (∑ i : Fin (blockLen sys hα k),
          if blockStart sys hα k + i.1 ∈ E then blockWeight sys hα k i * |(c • u).val i| else 0) =
          |c| * (∑ i : Fin (blockLen sys hα k),
            if blockStart sys hα k + i.1 ∈ E then blockWeight sys hα k i * |u.val i| else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        split_ifs
        · simp [hval, smul_eq_mul, abs_mul]
          ring
        · simp
      rw [heq]
      exact mul_le_mul_of_nonneg_left
        (le_csSup (blockSchreierSet_bddAbove sys hα k u) ⟨E, hE, rfl⟩) (abs_nonneg c)
    calc ((k + 1 : ℝ) ^ 2) * sSup (blockSchreierSet sys hα k (c • u))
        ≤ ((k + 1 : ℝ) ^ 2) * (|c| * sSup (blockSchreierSet sys hα k u)) :=
          mul_le_mul_of_nonneg_left hsup hc2_nn
      _ = |c| * (((k + 1 : ℝ) ^ 2) * sSup (blockSchreierSet sys hα k u)) := by ring
      _ ≤ |c| * blockNorm sys hα k u :=
          mul_le_mul_of_nonneg_left (le_max_of_le_right (le_max_right _ _)) (abs_nonneg c)

private noncomputable instance instNormBlockVec (sys : ApproxSystem) {α : Ordinal.{0}}
    (hα : α < ω₁) (k : ℕ) : Norm (BlockVec sys hα k) :=
  ⟨blockNorm sys hα k⟩

private noncomputable instance instNormedAddCommGroupBlockVec (sys : ApproxSystem)
    {α : Ordinal.{0}} (hα : α < ω₁) (k : ℕ) : NormedAddCommGroup (BlockVec sys hα k) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := blockNorm sys hα k
      map_zero' := blockNorm_zero sys hα k
      add_le' := blockNorm_add_le sys hα k
      neg' := blockNorm_neg sys hα k
      eq_zero_of_map_eq_zero' := fun u hu ↦ by
        have hle : ‖u.val‖ ≤ 0 := (le_max_left _ _).trans hu.le
        have h0 : u.val = 0 := norm_le_zero_iff.mp hle
        ext
        exact congrFun h0 _ }

private noncomputable instance instNormedSpaceBlockVec (sys : ApproxSystem) {α : Ordinal.{0}}
    (hα : α < ω₁) (k : ℕ) : NormedSpace ℝ (BlockVec sys hα k) where
  norm_smul_le c u := by
    rw [Real.norm_eq_abs]
    exact blockNorm_smul_le sys hα k c u

private lemma norm_blockVec_le_const_mul_val (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) (u : BlockVec sys hα k) :
    ‖u‖ ≤ (1 + (k + 1 : ℝ) ^ 2) * ‖u.val‖ := by
  have hw_nn := (blockWeight_spec sys hα k).1
  have hw_sum := (blockWeight_spec sys hα k).2.1
  have hval_nn : 0 ≤ ‖u.val‖ := norm_nonneg _
  have hterm1 : ‖u.val‖ ≤ (1 + (k + 1 : ℝ) ^ 2) * ‖u.val‖ := by
    have hc : (0 : ℝ) ≤ (k + 1 : ℝ) ^ 2 := by positivity
    nlinarith
  have hsum_le : |∑ i, blockWeight sys hα k i * u.val i| ≤ ‖u.val‖ := by
    calc |∑ i, blockWeight sys hα k i * u.val i|
        ≤ ∑ i, |blockWeight sys hα k i * u.val i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i, blockWeight sys hα k i * |u.val i| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hw_nn i)]
      _ ≤ ∑ i, blockWeight sys hα k i * ‖u.val‖ :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (norm_le_pi_norm u.val i) (hw_nn i)
      _ = ‖u.val‖ := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hsup_le : sSup (blockSchreierSet sys hα k u) ≤ ‖u.val‖ := by
    refine csSup_le (blockSchreierSet_nonempty sys hα k u) ?_
    rintro _ ⟨E, _, rfl⟩
    calc ∑ i : Fin (blockLen sys hα k),
            (if blockStart sys hα k + i.1 ∈ E then blockWeight sys hα k i * |u.val i| else 0)
        ≤ ∑ i : Fin (blockLen sys hα k), blockWeight sys hα k i * ‖u.val‖ := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          split_ifs
          · exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u.val i) (hw_nn i)
          · exact mul_nonneg (hw_nn i) hval_nn
      _ = ‖u.val‖ := by rw [← Finset.sum_mul, hw_sum, one_mul]
  have hc2_nn : 0 ≤ (k + 1 : ℝ) ^ 2 := by positivity
  refine max_le hterm1 (max_le ?_ ?_)
  · calc ((k + 1 : ℝ) ^ 2) * |∑ i, blockWeight sys hα k i * u.val i|
        ≤ ((k + 1 : ℝ) ^ 2) * ‖u.val‖ := mul_le_mul_of_nonneg_left hsum_le hc2_nn
      _ ≤ (1 + (k + 1 : ℝ) ^ 2) * ‖u.val‖ := by nlinarith
  · calc ((k + 1 : ℝ) ^ 2) * sSup (blockSchreierSet sys hα k u)
        ≤ ((k + 1 : ℝ) ^ 2) * ‖u.val‖ := mul_le_mul_of_nonneg_left hsup_le hc2_nn
      _ ≤ (1 + (k + 1 : ℝ) ^ 2) * ‖u.val‖ := by nlinarith

private noncomputable instance instCompleteSpaceBlockVec (sys : ApproxSystem) {α : Ordinal.{0}}
    (hα : α < ω₁) (k : ℕ) : CompleteSpace (BlockVec sys hα k) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hval_cauchy : CauchySeq (fun n ↦ (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    simp only [dist_eq_norm] at hN ⊢
    exact (le_max_left _ _).trans_lt (hN m hm n hn)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hval_cauchy
  refine ⟨⟨v⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hv ⊢
  intro ε hε
  let C : ℝ := 1 + (k + 1 : ℝ) ^ 2
  have hC : 0 < C := by positivity
  obtain ⟨N, hN⟩ := hv (ε / C) (div_pos hε hC)
  refine ⟨N, fun n hn ↦ ?_⟩
  simp only [dist_eq_norm] at hN ⊢
  have hsub : ((u n - ⟨v⟩ : BlockVec sys hα k).val) = (u n).val - v := rfl
  calc ‖u n - ⟨v⟩‖ ≤ C * ‖((u n - ⟨v⟩ : BlockVec sys hα k).val)‖ :=
        norm_blockVec_le_const_mul_val sys hα k _
    _ = C * ‖(u n).val - v‖ := by rw [hsub]
    _ < C * (ε / C) := mul_lt_mul_of_pos_left (hN n hn) hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

private lemma norm_blockVec_single (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) (i : Fin (blockLen sys hα k)) :
    ‖(⟨Pi.single i 1⟩ : BlockVec sys hα k)‖ = 1 := by
  let u : BlockVec sys hα k := ⟨Pi.single i 1⟩
  have hval_norm : ‖u.val‖ = 1 := by
    simp [u, Pi.norm_single]
  have hw_nn := (blockWeight_spec sys hα k).1
  have hw_schreier := (blockWeight_spec sys hα k).2.2.1
  have hsingle_le : blockWeight sys hα k i ≤ 1 / ((((k + 1) ^ 2 : ℕ) : ℝ) + 1) := by
    have hsing := hw_schreier {blockStart sys hα k + i.1}
      (singleton_mem_schreierFamily sys _ _)
    have hsum_eq : (∑ j : Fin (blockLen sys hα k),
        if blockStart sys hα k + j.1 ∈ ({blockStart sys hα k + i.1} : Finset ℕ) then
          blockWeight sys hα k j else 0) = blockWeight sys hα k i := by
      refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
      · have hne : blockStart sys hα k + j.1 ≠ blockStart sys hα k + i.1 := by
          intro heq
          apply hj
          exact Fin.ext (by omega)
        split_ifs with hmem
        · rw [Finset.mem_singleton] at hmem
          exact absurd hmem hne
        · rfl
      · simp
    rwa [hsum_eq] at hsing
  have hratio_le : ((k + 1 : ℝ) ^ 2) * (1 / ((((k + 1) ^ 2 : ℕ) : ℝ) + 1)) ≤ 1 := by
    have hpos : (0 : ℝ) < (((k + 1) ^ 2 : ℕ) : ℝ) + 1 := by positivity
    rw [mul_one_div, div_le_one hpos]
    push_cast
    linarith
  have hterm2 : ((k + 1 : ℝ) ^ 2) * |∑ j, blockWeight sys hα k j * u.val j| ≤ 1 := by
    have hsum_eq : (∑ j, blockWeight sys hα k j * u.val j) = blockWeight sys hα k i := by
      refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
      · simp [u, Pi.single_eq_of_ne hj]
      · simp [u]
    rw [hsum_eq, abs_of_nonneg (hw_nn i)]
    exact (mul_le_mul_of_nonneg_left hsingle_le (by positivity)).trans hratio_le
  have hterm3 : ((k + 1 : ℝ) ^ 2) * sSup (blockSchreierSet sys hα k u) ≤ 1 := by
    have hsup_le : sSup (blockSchreierSet sys hα k u) ≤ blockWeight sys hα k i := by
      refine csSup_le (blockSchreierSet_nonempty sys hα k u) ?_
      rintro _ ⟨E, _, rfl⟩
      have hsum_eq : (∑ j : Fin (blockLen sys hα k),
          if blockStart sys hα k + j.1 ∈ E then blockWeight sys hα k j * |u.val j| else 0) =
          if blockStart sys hα k + i.1 ∈ E then blockWeight sys hα k i else 0 := by
        refine (Finset.sum_eq_single i (fun j _ hj ↦ ?_)
          (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
        · simp [u, Pi.single_eq_of_ne hj]
        · simp [u]
      rw [hsum_eq]
      split_ifs
      · exact le_rfl
      · exact hw_nn i
    exact (mul_le_mul_of_nonneg_left (hsup_le.trans hsingle_le) (by positivity)).trans hratio_le
  apply le_antisymm
  · exact max_le hval_norm.le (max_le hterm2 hterm3)
  · exact hval_norm.symm.le.trans (le_max_left _ _)

private lemma norm_blockVec_schreier_mod_le (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (k : ℕ) {A : Finset ℕ} (hA : A ∈ SchreierFamily sys (α + k))
    (u v : BlockVec sys hα k) {B : ℝ} (hB : 0 ≤ B)
    (houtside : ∀ i : Fin (blockLen sys hα k), blockStart sys hα k + i.1 ∉ A → v.val i = u.val i)
    (hinside : ∀ i : Fin (blockLen sys hα k), blockStart sys hα k + i.1 ∈ A → |v.val i| ≤ B) :
    ‖v‖ ≤ (2 + B) * max ‖u‖ 1 := by
  have hw_nn := (blockWeight_spec sys hα k).1
  have hw_schreier := (blockWeight_spec sys hα k).2.2.1 A hA
  have hM_ge1 : 1 ≤ max ‖u‖ 1 := le_max_right _ _
  have hu_le_M : ‖u‖ ≤ max ‖u‖ 1 := le_max_left _ _
  have hu_val_le : ‖u.val‖ ≤ max ‖u‖ 1 := (le_max_left _ _).trans hu_le_M
  have hv_pt : ∀ i : Fin (blockLen sys hα k), |v.val i| ≤ max |u.val i| B := by
    intro i
    by_cases hi : blockStart sys hα k + i.1 ∈ A
    · exact (hinside i hi).trans (le_max_right _ _)
    · rw [houtside i hi]
      exact le_max_left _ _
  have hv_val_le : ‖v.val‖ ≤ (1 + B) * max ‖u‖ 1 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    have h1 : |u.val i| ≤ (1 + B) * max ‖u‖ 1 := by
      have hu_i : |u.val i| ≤ max ‖u‖ 1 := (norm_le_pi_norm u.val i).trans hu_val_le
      nlinarith
    have h2 : B ≤ (1 + B) * max ‖u‖ 1 := by nlinarith
    exact (hv_pt i).trans (max_le h1 h2)
  have hterm1 : ‖v.val‖ ≤ (2 + B) * max ‖u‖ 1 :=
    hv_val_le.trans (by nlinarith)
  have hdiff_le : |∑ i, blockWeight sys hα k i * v.val i| ≤
      |∑ i, blockWeight sys hα k i * u.val i| +
        (∑ i, if blockStart sys hα k + i.1 ∈ A then blockWeight sys hα k i else 0) *
          ((1 + B) * max ‖u‖ 1) := by
    have hsplit : (∑ i, blockWeight sys hα k i * v.val i) =
        (∑ i, blockWeight sys hα k i * u.val i) +
          (∑ i, if blockStart sys hα k + i.1 ∈ A then
            blockWeight sys hα k i * (v.val i - u.val i) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : blockStart sys hα k + i.1 ∈ A
      · simp [hi]; ring
      · simp [hi, houtside i hi]
    rw [hsplit]
    have htri : |(∑ i, blockWeight sys hα k i * u.val i) +
            (∑ i, if blockStart sys hα k + i.1 ∈ A then
              blockWeight sys hα k i * (v.val i - u.val i) else 0)| ≤
        |∑ i, blockWeight sys hα k i * u.val i| +
          |∑ i, if blockStart sys hα k + i.1 ∈ A then
            blockWeight sys hα k i * (v.val i - u.val i) else 0| := abs_add_le _ _
    have habs_sum : |∑ i, if blockStart sys hα k + i.1 ∈ A then
            blockWeight sys hα k i * (v.val i - u.val i) else 0| ≤
        ∑ i, |if blockStart sys hα k + i.1 ∈ A then
          blockWeight sys hα k i * (v.val i - u.val i) else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    have hterm_sum : (∑ i, |if blockStart sys hα k + i.1 ∈ A then
            blockWeight sys hα k i * (v.val i - u.val i) else 0|) ≤
        (∑ i, if blockStart sys hα k + i.1 ∈ A then blockWeight sys hα k i else 0) *
          ((1 + B) * max ‖u‖ 1) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi : blockStart sys hα k + i.1 ∈ A
      · simp only [hi, ↓reduceIte, abs_mul, abs_of_nonneg (hw_nn i)]
        refine mul_le_mul_of_nonneg_left ?_ (hw_nn i)
        calc |v.val i - u.val i| ≤ |v.val i| + |u.val i| := abs_sub _ _
          _ ≤ B + max ‖u‖ 1 :=
              add_le_add (hinside i hi) ((norm_le_pi_norm u.val i).trans hu_val_le)
          _ ≤ (1 + B) * max ‖u‖ 1 := by nlinarith
      · simp [hi]
    linarith
  have hratio_le : ((k + 1 : ℝ) ^ 2) * (1 / ((((k + 1) ^ 2 : ℕ) : ℝ) + 1)) ≤ 1 := by
    have hpos : (0 : ℝ) < (((k + 1) ^ 2 : ℕ) : ℝ) + 1 := by positivity
    rw [mul_one_div, div_le_one hpos]
    push_cast
    linarith
  have hc2_nn : 0 ≤ (k + 1 : ℝ) ^ 2 := by positivity
  have hterm2 : ((k + 1 : ℝ) ^ 2) * |∑ i, blockWeight sys hα k i * v.val i| ≤
      (2 + B) * max ‖u‖ 1 := by
    have hu_t2 : ((k + 1 : ℝ) ^ 2) * |∑ i, blockWeight sys hα k i * u.val i| ≤ max ‖u‖ 1 :=
      (le_max_of_le_right (le_max_left _ _)).trans hu_le_M
    calc ((k + 1 : ℝ) ^ 2) * |∑ i, blockWeight sys hα k i * v.val i|
        ≤ ((k + 1 : ℝ) ^ 2) * |∑ i, blockWeight sys hα k i * u.val i| +
            (((k + 1 : ℝ) ^ 2) *
              (∑ i, if blockStart sys hα k + i.1 ∈ A then blockWeight sys hα k i else 0)) *
              ((1 + B) * max ‖u‖ 1) := by
          have := mul_le_mul_of_nonneg_left hdiff_le hc2_nn
          linarith
      _ ≤ max ‖u‖ 1 + 1 * ((1 + B) * max ‖u‖ 1) := by
          gcongr
          exact (mul_le_mul_of_nonneg_left hw_schreier hc2_nn).trans hratio_le
      _ = (2 + B) * max ‖u‖ 1 := by ring
  have hsup_le : sSup (blockSchreierSet sys hα k v) ≤
      sSup (blockSchreierSet sys hα k u) +
        (∑ i, if blockStart sys hα k + i.1 ∈ A then blockWeight sys hα k i else 0) * B := by
    refine csSup_le (blockSchreierSet_nonempty sys hα k v) ?_
    rintro _ ⟨E, hE, rfl⟩
    calc ∑ i : Fin (blockLen sys hα k),
            (if blockStart sys hα k + i.1 ∈ E then blockWeight sys hα k i * |v.val i| else 0)
        ≤ (∑ i : Fin (blockLen sys hα k),
            if blockStart sys hα k + i.1 ∈ E then blockWeight sys hα k i * |u.val i| else 0) +
          (∑ i : Fin (blockLen sys hα k),
            if blockStart sys hα k + i.1 ∈ A then blockWeight sys hα k i else 0) * B := by
          rw [Finset.sum_mul, ← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases hiA : blockStart sys hα k + i.1 ∈ A
          · by_cases hiE : blockStart sys hα k + i.1 ∈ E
            · simp only [hiE, hiA, ↓reduceIte]
              have h1 := mul_le_mul_of_nonneg_left (hinside i hiA) (hw_nn i)
              have h2 : 0 ≤ blockWeight sys hα k i * |u.val i| :=
                mul_nonneg (hw_nn i) (abs_nonneg _)
              linarith
            · simp only [hiE, hiA, ↓reduceIte, zero_add]
              exact mul_nonneg (hw_nn i) hB
          · simp only [hiA, ↓reduceIte]
            by_cases hiE : blockStart sys hα k + i.1 ∈ E
            · simp [hiE, houtside i hiA]
            · simp [hiE]
      _ ≤ sSup (blockSchreierSet sys hα k u) +
          (∑ i : Fin (blockLen sys hα k),
            if blockStart sys hα k + i.1 ∈ A then blockWeight sys hα k i else 0) * B :=
          add_le_add
            (le_csSup (blockSchreierSet_bddAbove sys hα k u) ⟨E, hE, rfl⟩) le_rfl
  have hterm3 : ((k + 1 : ℝ) ^ 2) * sSup (blockSchreierSet sys hα k v) ≤
      (2 + B) * max ‖u‖ 1 := by
    have hu_t3 : ((k + 1 : ℝ) ^ 2) * sSup (blockSchreierSet sys hα k u) ≤ max ‖u‖ 1 :=
      (le_max_of_le_right (le_max_right _ _)).trans hu_le_M
    calc ((k + 1 : ℝ) ^ 2) * sSup (blockSchreierSet sys hα k v)
        ≤ ((k + 1 : ℝ) ^ 2) * sSup (blockSchreierSet sys hα k u) +
            (((k + 1 : ℝ) ^ 2) *
              (∑ i, if blockStart sys hα k + i.1 ∈ A then blockWeight sys hα k i else 0)) * B := by
          have := mul_le_mul_of_nonneg_left hsup_le hc2_nn
          linarith
      _ ≤ max ‖u‖ 1 + 1 * B := by
          gcongr
          exact (mul_le_mul_of_nonneg_left hw_schreier hc2_nn).trans hratio_le
      _ ≤ (2 + B) * max ‖u‖ 1 := by nlinarith
  exact max_le hterm1 (max_le hterm2 hterm3)

private noncomputable def rawBasisVec (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (n : ℕ) : lp (fun k : ℕ ↦ BlockVec sys hα k) ⊤ :=
  let p := blockIndexEquiv sys hα n
  lp.single ⊤ p.1 ⟨Pi.single p.2 1⟩

private lemma rawBasisVec_coord_apply (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (j k : ℕ) (i : Fin (blockLen sys hα k)) :
    (rawBasisVec sys hα j k).val i = if ofBlockSigma sys hα ⟨k, i⟩ = j then 1 else 0 := by
  dsimp only [rawBasisVec]
  rcases hp : blockIndexEquiv sys hα j with ⟨kp, ip⟩
  rw [lp.coeFn_single]
  by_cases hkp : k = kp
  · subst hkp
    simp only [Pi.single_eq_same, Pi.single_apply]
    have hiff : (i = ip) ↔ (ofBlockSigma sys hα ⟨k, i⟩ = j) := by
      have hp_inv : ofBlockSigma sys hα ⟨k, ip⟩ = j := by
        rw [← hp]
        exact ofBlockSigma_toBlockSigma sys hα j
      constructor
      · rintro rfl
        exact hp_inv
      · intro heq
        have hsig : (⟨k, i⟩ : Σ m : ℕ, Fin (blockLen sys hα m)) = ⟨k, ip⟩ := by
          rw [← toBlockSigma_ofBlockSigma sys hα ⟨k, i⟩, heq]
          exact hp
        exact eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
    by_cases hi : i = ip
    · subst hi
      simp [hiff.mp rfl]
    · have hne : ofBlockSigma sys hα ⟨k, i⟩ ≠ j := fun h ↦ hi (hiff.mpr h)
      simp [hi, hne]
  · rw [Pi.single_eq_of_ne hkp]
    have hne : ofBlockSigma sys hα ⟨k, i⟩ ≠ j := by
      intro heq
      apply hkp
      have hsig : (⟨k, i⟩ : Σ m : ℕ, Fin (blockLen sys hα m)) = ⟨kp, ip⟩ := by
        rw [← toBlockSigma_ofBlockSigma sys hα ⟨k, i⟩, heq]
        exact hp
      exact congrArg Sigma.fst hsig
    have hzero : ((0 : BlockVec sys hα k).val i) = 0 := rfl
    rw [hzero]
    simp [hne]

private noncomputable def counterexampleSpace (sys : ApproxSystem) {α : Ordinal.{0}}
    (hα : α < ω₁) : Submodule ℝ (lp (fun k : ℕ ↦ BlockVec sys hα k) ⊤) :=
  Submodule.topologicalClosure (Submodule.span ℝ (Set.range (rawBasisVec sys hα)))

private noncomputable def counterexampleBasisVec (sys : ApproxSystem) {α : Ordinal.{0}}
    (hα : α < ω₁) (n : ℕ) : counterexampleSpace sys hα :=
  ⟨rawBasisVec sys hα n,
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)⟩

private noncomputable def counterexampleCoord (sys : ApproxSystem) {α : Ordinal.{0}}
    (hα : α < ω₁) (n : ℕ) : counterexampleSpace sys hα →L[ℝ] ℝ :=
  let p := blockIndexEquiv sys hα n
  let evalBlock : BlockVec sys hα p.1 →L[ℝ] ℝ :=
    LinearMap.mkContinuousOfExistsBound
      { toFun := fun u ↦ u.val p.2
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      ⟨1, fun u ↦ by
        rw [one_mul, Real.norm_eq_abs]
        exact (norm_le_pi_norm u.val p.2).trans (le_max_left _ _)⟩
  evalBlock.comp ((lp.evalCLM ℝ (fun k : ℕ ↦ BlockVec sys hα k) ⊤ p.1).comp
    (counterexampleSpace sys hα).subtypeL)

private noncomputable def counterexampleBasis (sys : ApproxSystem) {α : Ordinal.{0}}
    (hα : α < ω₁) : GreedyBasis.MarkushevichBasis ℝ (counterexampleSpace sys hα) where
  basis := counterexampleBasisVec sys hα
  coord := counterexampleCoord sys hα
  biorthogonal i j := by
    dsimp only [counterexampleCoord, counterexampleBasisVec]
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, lp.evalCLM_apply,
      LinearMap.mkContinuousOfExistsBound_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [rawBasisVec_coord_apply]
    have hinv : ofBlockSigma sys hα (blockIndexEquiv sys hα i) = i :=
      ofBlockSigma_toBlockSigma sys hα i
    rw [hinv]
  dense_span := by
    rw [dense_iff_closure_eq]
    ext x
    simp only [Set.mem_univ, iff_true]
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hx_mem : x.1 ∈ closure (Submodule.span ℝ (Set.range (rawBasisVec sys hα)) :
        Set (lp (fun k : ℕ ↦ BlockVec sys hα k) ⊤)) := x.2
    rw [Metric.mem_closure_iff] at hx_mem
    obtain ⟨z, hz_span, hz_dist⟩ := hx_mem ε hε
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hz_span
    obtain ⟨f, rfl⟩ := hz_span
    refine ⟨f.sum fun n c ↦ c • counterexampleBasisVec sys hα n,
      Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩), ?_⟩
    have hcoe : ((f.sum fun n c ↦ c • counterexampleBasisVec sys hα n :
        counterexampleSpace sys hα) : lp (fun k : ℕ ↦ BlockVec sys hα k) ⊤) =
        f.sum fun n c ↦ c • rawBasisVec sys hα n := by
      simp [Finsupp.sum, counterexampleBasisVec]
    rw [Subtype.dist_eq, hcoe]
    exact hz_dist
  total x hx := by
    ext k
    rcases hk : x.1 k with ⟨val⟩
    have hval0 : val = 0 := by
      ext i
      have h0 := hx (ofBlockSigma sys hα ⟨k, i⟩)
      dsimp only [counterexampleCoord] at h0
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, lp.evalCLM_apply,
        LinearMap.mkContinuousOfExistsBound_apply, LinearMap.coe_mk, AddHom.coe_mk] at h0
      have hidx : blockIndexEquiv sys hα (ofBlockSigma sys hα ⟨k, i⟩) = ⟨k, i⟩ :=
        toBlockSigma_ofBlockSigma sys hα ⟨k, i⟩
      rw [hidx, hk] at h0
      exact h0
    subst hval0
    rfl
  seminormalized := by
    refine ⟨1, 1, zero_lt_one, fun n ↦ ?_, fun n x ↦ ?_⟩
    · have hnorm : ‖counterexampleBasisVec sys hα n‖ = 1 := by
        change ‖rawBasisVec sys hα n‖ = 1
        dsimp only [rawBasisVec]
        rw [lp.norm_single (by simp)]
        exact norm_blockVec_single sys hα _ _
      exact ⟨hnorm.ge, hnorm.le⟩
    · rw [one_mul, Real.norm_eq_abs]
      dsimp only [counterexampleCoord]
      simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, lp.evalCLM_apply,
        LinearMap.mkContinuousOfExistsBound_apply, LinearMap.coe_mk, AddHom.coe_mk]
      exact (norm_le_pi_norm _ _).trans ((le_max_left _ _).trans
        (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 _))

private lemma counterexampleBasis_coord_proj (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁)
    (A : Finset ℕ) (x : counterexampleSpace sys hα) (k : ℕ) (i : Fin (blockLen sys hα k)) :
    (((counterexampleBasis sys hα).proj A x).1 k).val i =
      if blockStart sys hα k + i.1 ∈ A then (x.1 k).val i else 0 := by
  let b := counterexampleBasis sys hα
  let n := ofBlockSigma sys hα ⟨k, i⟩
  have hidx : blockIndexEquiv sys hα n = ⟨k, i⟩ := toBlockSigma_ofBlockSigma sys hα ⟨k, i⟩
  have hcoord : b.coord n (b.proj A x) = (((b.proj A x).1 k).val i) := by
    dsimp only [b, counterexampleBasis, counterexampleCoord]
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, lp.evalCLM_apply,
      LinearMap.mkContinuousOfExistsBound_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hidx]
  have hcoord_x : b.coord n x = (x.1 k).val i := by
    dsimp only [b, counterexampleBasis, counterexampleCoord]
    simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, lp.evalCLM_apply,
      LinearMap.mkContinuousOfExistsBound_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hidx]
  rw [← hcoord, b.proj_def, b.coord_sum, hcoord_x]
  rfl

/-- Beanland–Chu fixed-order Schreier unconditionality counterexample (`main.tex:239`, citing
Beanland and Chu, *Canad. J. Math.* **76** (2024), Theorem 1.11): for every countable ordinal
`α < ω₁`, there exists a Banach space `X` with a normalized Markushevich basis `b` that is
`S_{α + n}`-unconditional for every `n : ℕ`, yet `b` is neither unconditional nor greedy. -/
theorem exists_basis_schreierSucc_not_unconditional
    (sys : ApproxSystem) {α : Ordinal.{0}} (hα : α < ω₁) :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X) (_ : CompleteSpace X)
      (b : GreedyBasis.MarkushevichBasis ℝ X),
      (∀ n : ℕ, ‖b n‖ = 1) ∧
      (∀ n : ℕ, IsFamilyUnconditional b (SchreierFamily sys (α + n))) ∧
      ¬b.IsUnconditional ∧ ¬b.IsGreedy := by
  let X := counterexampleSpace sys hα
  have : Fact (1 ≤ (⊤ : ℝ≥0∞)) := ⟨le_top⟩
  have hcomplete : CompleteSpace ↥X :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let b := counterexampleBasis sys hα
  refine ⟨X, inferInstance, inferInstance, hcomplete, b, ?_, ?_, ?_⟩
  · intro n
    change ‖rawBasisVec sys hα n‖ = 1
    dsimp only [rawBasisVec]
    rw [lp.norm_single (by simp)]
    exact norm_blockVec_single sys hα _ _
  · intro n
    rw [isFamilyUnconditional_iff]
    let M_n : ℝ := 1 + ∑ k ∈ Finset.range n, (1 + (k + 1 : ℝ) ^ 2)
    let C_n : ℝ := max 3 M_n
    refine ⟨C_n, ?_⟩
    rw [isFamilyUnconditionalWith_iff]
    refine ⟨by positivity, fun x A hA ↦ ?_⟩
    change ‖(x - b.proj A x).1‖ ≤ C_n * ‖x.1‖
    refine lp.norm_le_of_forall_le (by positivity) fun k ↦ ?_
    by_cases hkn : n ≤ k
    · have hA_k : A ∈ SchreierFamily sys (α + k) :=
        schreierFamily_add_nat_mono sys hkn Subset.rfl hA
      by_cases hx0 : ‖x.1‖ = 0
      · have hx_eq : x = 0 := Subtype.ext (norm_eq_zero.mp hx0)
        subst hx_eq
        simp [b.proj_def]
      · have hx_pos : 0 < ‖x.1‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
        let s : ℝ := ‖x.1‖⁻¹
        have hs_pos : 0 < s := inv_pos.mpr hx_pos
        have hu_le1 : ‖s • x.1 k‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos]
          calc s * ‖x.1 k‖ ≤ s * ‖x.1‖ :=
                mul_le_mul_of_nonneg_left
                  (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 k) hs_pos.le
            _ = 1 := inv_mul_cancel₀ hx0
        have hmod := norm_blockVec_schreier_mod_le sys hα k hA_k (s • x.1 k)
          (s • (x - b.proj A x).1 k) le_rfl
          (fun i hi ↦ by
            have hc := counterexampleBasis_coord_proj sys hα A x k i
            have hsub : ((x - b.proj A x).1 k).val i =
                (x.1 k).val i - ((b.proj A x).1 k).val i := rfl
            have hsmul : ((s • (x - b.proj A x).1 k).val i) =
                s * (((x - b.proj A x).1 k).val i) := rfl
            rw [hsmul, hsub, hc]
            simp [hi]
            rfl)
          (fun i hi ↦ by
            have hc := counterexampleBasis_coord_proj sys hα A x k i
            have hsub : ((x - b.proj A x).1 k).val i =
                (x.1 k).val i - ((b.proj A x).1 k).val i := rfl
            have hsmul : ((s • (x - b.proj A x).1 k).val i) =
                s * (((x - b.proj A x).1 k).val i) := rfl
            rw [hsmul, hsub, hc]
            simp [hi])
        have hmax1 : max ‖s • x.1 k‖ 1 = 1 := max_eq_right hu_le1
        rw [hmax1, add_zero, mul_one, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos] at hmod
        have h3_le : (3 : ℝ) ≤ C_n := le_max_left _ _
        calc ‖(x - b.proj A x).1 k‖ = ‖x.1‖ * (s * ‖(x - b.proj A x).1 k‖) := by
              dsimp only [s]
              field_simp [hx0]
          _ ≤ ‖x.1‖ * 2 := mul_le_mul_of_nonneg_left hmod hx_pos.le
          _ ≤ C_n * ‖x.1‖ := by nlinarith
    · have hk_lt : k < n := by omega
      have hval_le : ‖((x - b.proj A x).1 k).val‖ ≤ ‖x.1‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i
        have hc := counterexampleBasis_coord_proj sys hα A x k i
        have hsub : ((x - b.proj A x).1 k).val i =
            (x.1 k).val i - ((b.proj A x).1 k).val i := rfl
        rw [Real.norm_eq_abs, hsub, hc]
        split_ifs
        · simp [norm_nonneg]
        · rw [sub_zero, ← Real.norm_eq_abs]
          exact (norm_le_pi_norm (x.1 k).val i).trans
            ((le_max_left _ _).trans (lp.norm_apply_le_norm ENNReal.top_ne_zero x.1 k))
      have hconst_le : 1 + (k + 1 : ℝ) ^ 2 ≤ C_n := by
        have hmem : 1 + (k + 1 : ℝ) ^ 2 ≤ ∑ j ∈ Finset.range n, (1 + (j + 1 : ℝ) ^ 2) :=
          Finset.single_le_sum (f := fun j : ℕ ↦ 1 + (j + 1 : ℝ) ^ 2)
            (fun j _ ↦ by positivity) (Finset.mem_range.mpr hk_lt)
        have hle_M : 1 + (k + 1 : ℝ) ^ 2 ≤ M_n := by dsimp only [M_n]; linarith
        exact hle_M.trans (le_max_right _ _)
      calc ‖(x - b.proj A x).1 k‖ ≤ (1 + (k + 1 : ℝ) ^ 2) * ‖((x - b.proj A x).1 k).val‖ :=
            norm_blockVec_le_const_mul_val sys hα k _
        _ ≤ C_n * ‖x.1‖ := by
            have h1 : 0 ≤ 1 + (k + 1 : ℝ) ^ 2 := by positivity
            nlinarith [norm_nonneg ((x - b.proj A x).1 k).val, norm_nonneg x.1]
  · have hnot_unc : ¬b.IsUnconditional := by
      rw [b.isUnconditional_iff]
      rintro ⟨K_u, hKu⟩
      rw [b.isUnconditionalWith_iff] at hKu
      obtain ⟨_, hKu⟩ := hKu
      let k : ℕ := max 1 (Nat.ceil K_u + 1)
      have hk1 : 1 ≤ k := le_max_left _ _
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
      have hk_gt : K_u < (k : ℝ) + 1 := by
        have hceil : K_u ≤ (Nat.ceil K_u : ℝ) := Nat.le_ceil K_u
        have hle : (Nat.ceil K_u + 1 : ℕ) ≤ k := le_max_right _ _
        have hleR : ((Nat.ceil K_u + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hle
        push_cast at hleR
        linarith
      let u_bad : BlockVec sys hα k :=
        ⟨Fin.addCases (fun _ : Fin (blockL₁ sys hα k) ↦ -(1 / (k : ℝ)))
          (fun _ : Fin (blockL₂ sys hα k) ↦ 1)⟩
      have hu_val_le1 : ‖u_bad.val‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg zero_le_one]
        intro i
        rw [Real.norm_eq_abs]
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
        · simp only [u_bad, Fin.addCases_left, abs_neg, abs_div, abs_one, abs_of_pos hk_pos]
          rw [div_le_one hk_pos]
          exact_mod_cast hk1
        · simp [u_bad]
      have hu_wsum_zero : ∑ i, blockWeight sys hα k i * u_bad.val i = 0 := by
        change ∑ i : Fin (blockL₁ sys hα k + blockL₂ sys hα k),
          blockWeight sys hα k i * u_bad.val i = 0
        rw [Fin.sum_univ_add]
        have hleft : (∑ i : Fin (blockL₁ sys hα k),
            blockWeight sys hα k (Fin.castAdd (blockL₂ sys hα k) i) *
              u_bad.val (Fin.castAdd (blockL₂ sys hα k) i)) =
            -(1 / ((k : ℝ) + 1)) := by
          have hw_left : ∑ i : Fin (blockL₁ sys hα k),
              blockWeight sys hα k (Fin.castAdd (blockL₂ sys hα k) i) =
              (k : ℝ) / ((k : ℝ) + 1) := by
            have htot : (∑ i : Fin (blockL₁ sys hα k + blockL₂ sys hα k),
                blockWeight sys hα k i) = 1 := (blockWeight_spec sys hα k).2.1
            have hright := (blockWeight_spec sys hα k).2.2.2
            rw [Fin.sum_univ_add (f := fun i : Fin (blockL₁ sys hα k + blockL₂ sys hα k) ↦
              blockWeight sys hα k i)] at htot
            have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hsub : (∑ x : Fin (blockL₁ sys hα k),
                blockWeight sys hα k (Fin.castAdd (blockL₂ sys hα k) x)) =
                1 - 1 / ((k : ℝ) + 1) := by linarith
            rw [hsub]
            field_simp [hk1_pos.ne']
            ring
          simp only [u_bad, Fin.addCases_left, ← Finset.sum_mul, hw_left]
          have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          field_simp [hk_pos.ne', hk1_pos.ne']
        have hright : (∑ j : Fin (blockL₂ sys hα k),
            blockWeight sys hα k (Fin.natAdd (blockL₁ sys hα k) j) *
              u_bad.val (Fin.natAdd (blockL₁ sys hα k) j)) =
            1 / ((k : ℝ) + 1) := by
          simp only [u_bad, Fin.addCases_right, mul_one]
          exact (blockWeight_spec sys hα k).2.2.2
        rw [hleft, hright]
        ring
      have hu_norm_le1 : ‖u_bad‖ ≤ 1 := by
        have hw_nn := (blockWeight_spec sys hα k).1
        have hw_schreier := (blockWeight_spec sys hα k).2.2.1
        have hratio_le : ((k + 1 : ℝ) ^ 2) * (1 / ((((k + 1) ^ 2 : ℕ) : ℝ) + 1)) ≤ 1 := by
          have hpos : (0 : ℝ) < (((k + 1) ^ 2 : ℕ) : ℝ) + 1 := by positivity
          rw [mul_one_div, div_le_one hpos]
          push_cast
          linarith
        refine max_le hu_val_le1 (max_le ?_ ?_)
        · simp [hu_wsum_zero]
        · have hsup_le : sSup (blockSchreierSet sys hα k u_bad) ≤
              1 / ((((k + 1) ^ 2 : ℕ) : ℝ) + 1) := by
            refine csSup_le (blockSchreierSet_nonempty sys hα k u_bad) ?_
            rintro _ ⟨E, hE, rfl⟩
            calc ∑ i : Fin (blockLen sys hα k),
                    (if blockStart sys hα k + i.1 ∈ E then
                      blockWeight sys hα k i * |u_bad.val i| else 0)
                ≤ ∑ i : Fin (blockLen sys hα k),
                    (if blockStart sys hα k + i.1 ∈ E then blockWeight sys hα k i else 0) := by
                  refine Finset.sum_le_sum fun i _ ↦ ?_
                  split_ifs
                  · have habs : |u_bad.val i| ≤ 1 := by
                      rw [← Real.norm_eq_abs]
                      exact (norm_le_pi_norm u_bad.val i).trans hu_val_le1
                    calc blockWeight sys hα k i * |u_bad.val i|
                        ≤ blockWeight sys hα k i * 1 :=
                          mul_le_mul_of_nonneg_left habs (hw_nn i)
                      _ = blockWeight sys hα k i := mul_one _
                  · exact le_rfl
              _ ≤ 1 / ((((k + 1) ^ 2 : ℕ) : ℝ) + 1) := hw_schreier E hE
          exact (mul_le_mul_of_nonneg_left hsup_le (by positivity)).trans hratio_le
      let x_bad : X := ∑ i : Fin (blockLen sys hα k),
        u_bad.val i • b (blockStart sys hα k + i.1)
      have hx_block : ∀ m : ℕ, x_bad.1 m = if hm : m = k then hm ▸ u_bad else 0 := by
        intro m
        rcases hblk : x_bad.1 m with ⟨val⟩
        by_cases hmk : m = k
        · subst hmk
          simp only [↓reduceDIte]
          congr 1
          ext j
          have hcoord_j : b.coord (blockStart sys hα k + j.1) x_bad = val j := by
            dsimp only [b, counterexampleBasis, counterexampleCoord]
            simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, lp.evalCLM_apply,
              LinearMap.mkContinuousOfExistsBound_apply, LinearMap.coe_mk, AddHom.coe_mk]
            have hidx : blockIndexEquiv sys hα (blockStart sys hα k + j.1) = ⟨k, j⟩ :=
              toBlockSigma_ofBlockSigma sys hα ⟨k, j⟩
            rw [hidx, hblk]
          have hsum_j : b.coord (blockStart sys hα k + j.1) x_bad = u_bad.val j := by
            dsimp only [x_bad]
            rw [map_sum]
            refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_)
              (fun hj ↦ absurd (Finset.mem_univ j) hj)).trans ?_
            · rw [map_smul, b.biorthogonal_ne, smul_zero]
              intro heq
              apply hij
              ext
              omega
            · rw [map_smul, b.biorthogonal_self, smul_eq_mul, mul_one]
          exact hcoord_j.symm.trans hsum_j
        · simp only [hmk, ↓reduceDIte]
          have hval0 : val = 0 := by
            ext j
            have hcoord_j : b.coord (blockStart sys hα m + j.1) x_bad = val j := by
              dsimp only [b, counterexampleBasis, counterexampleCoord]
              simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, lp.evalCLM_apply,
                LinearMap.mkContinuousOfExistsBound_apply, LinearMap.coe_mk, AddHom.coe_mk]
              have hidx : blockIndexEquiv sys hα (blockStart sys hα m + j.1) = ⟨m, j⟩ :=
                toBlockSigma_ofBlockSigma sys hα ⟨m, j⟩
              rw [hidx, hblk]
            have hsum_j : b.coord (blockStart sys hα m + j.1) x_bad = 0 := by
              dsimp only [x_bad]
              rw [map_sum]
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              rw [map_smul, b.biorthogonal_ne, smul_zero]
              intro heq
              apply hmk
              have hsig : (⟨m, j⟩ : Σ r : ℕ, Fin (blockLen sys hα r)) = ⟨k, i⟩ := by
                rw [← toBlockSigma_ofBlockSigma sys hα ⟨m, j⟩,
                  ← toBlockSigma_ofBlockSigma sys hα ⟨k, i⟩]
                exact congrArg (toBlockSigma sys hα) heq
              exact congrArg Sigma.fst hsig
            exact hcoord_j.symm.trans hsum_j
          subst hval0
          rfl
      have hx_norm_le1 : ‖x_bad‖ ≤ 1 := by
        change ‖x_bad.1‖ ≤ 1
        refine lp.norm_le_of_forall_le zero_le_one fun m ↦ ?_
        rw [hx_block m]
        split_ifs with hmk
        · subst hmk
          exact hu_norm_le1
        · simp
      let A_k : Finset ℕ := Finset.univ.image
        (fun j : Fin (blockL₂ sys hα k) ↦ blockStart sys hα k + (blockL₁ sys hα k + j.1))
      have hproj_wsum : ∑ i, blockWeight sys hα k i * ((b.proj A_k x_bad).1 k).val i =
          1 / ((k : ℝ) + 1) := by
        change ∑ i : Fin (blockL₁ sys hα k + blockL₂ sys hα k),
          blockWeight sys hα k i * ((b.proj A_k x_bad).1 k).val i = 1 / ((k : ℝ) + 1)
        rw [Fin.sum_univ_add]
        have hleft0 : (∑ i : Fin (blockL₁ sys hα k),
            blockWeight sys hα k (Fin.castAdd (blockL₂ sys hα k) i) *
              ((b.proj A_k x_bad).1 k).val (Fin.castAdd (blockL₂ sys hα k) i)) = 0 := by
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hc := counterexampleBasis_coord_proj sys hα A_k x_bad k (Fin.castAdd _ i)
          have hnot : blockStart sys hα k + (Fin.castAdd (blockL₂ sys hα k) i).1 ∉ A_k := by
            simp only [A_k, Finset.mem_image, Finset.mem_univ, true_and, Fin.val_castAdd]
            rintro ⟨j, hj⟩
            have hi_lt := i.2
            omega
          rw [hc]
          split_ifs with hmem
          · exact absurd hmem hnot
          · simp
        have hright1 : (∑ j : Fin (blockL₂ sys hα k),
            blockWeight sys hα k (Fin.natAdd (blockL₁ sys hα k) j) *
              ((b.proj A_k x_bad).1 k).val (Fin.natAdd (blockL₁ sys hα k) j)) =
            1 / ((k : ℝ) + 1) := by
          have hterm : ∀ j : Fin (blockL₂ sys hα k),
              ((b.proj A_k x_bad).1 k).val (Fin.natAdd (blockL₁ sys hα k) j) = 1 := by
            intro j
            have hc := counterexampleBasis_coord_proj sys hα A_k x_bad k (Fin.natAdd _ j)
            have hmem : blockStart sys hα k + (Fin.natAdd (blockL₁ sys hα k) j).1 ∈ A_k := by
              simp only [A_k, Finset.mem_image, Finset.mem_univ, true_and, Fin.val_natAdd]
              exact ⟨j, rfl⟩
            rw [hc]
            simp only [hmem, ↓reduceIte]
            have hxk := hx_block k
            simp only [↓reduceDIte] at hxk
            rw [hxk]
            simp [u_bad]
          simp only [hterm, mul_one]
          exact (blockWeight_spec sys hα k).2.2.2
        rw [hleft0, zero_add, hright1]
      have hproj_ge : (k : ℝ) + 1 ≤ ‖b.proj A_k x_bad‖ := by
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hterm2 : ((k + 1 : ℝ) ^ 2) *
            |∑ i, blockWeight sys hα k i * ((b.proj A_k x_bad).1 k).val i| = (k : ℝ) + 1 := by
          rw [hproj_wsum, abs_of_pos (one_div_pos.mpr hk1_pos)]
          field_simp [hk1_pos.ne']
        calc (k : ℝ) + 1
            = ((k + 1 : ℝ) ^ 2) *
                |∑ i, blockWeight sys hα k i * ((b.proj A_k x_bad).1 k).val i| := hterm2.symm
          _ ≤ ‖(b.proj A_k x_bad).1 k‖ := le_max_of_le_right (le_max_left _ _)
          _ ≤ ‖b.proj A_k x_bad‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (b.proj A_k x_bad).1 k
      have hproj_le := hKu A_k x_bad
      have hle_Ku : ‖b.proj A_k x_bad‖ ≤ K_u := hproj_le.trans (by nlinarith)
      linarith
    refine ⟨hnot_unc, ?_⟩
    intro hb_greedy
    exact hnot_unc
      ((b.isGreedy_iff_isUnconditional_and_isSuperDemocratic
        (NormedSpace.IsQuasiNormedSpace.ofNormedSpace ℝ X)).mp hb_greedy).1

end CounterexampleSpace

end Papers.arxiv_2510_02783
