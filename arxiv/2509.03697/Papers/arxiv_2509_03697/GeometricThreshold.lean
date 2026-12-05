module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Rezzouk, "Criticality of the abelian
   sandpile in dimension 1", arXiv:2509.03697 (v1), https://arxiv.org/abs/2509.03697. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2509_03697.Barycenter
/-! # Positive Linear Recurrences and the Golden-Ratio Criticality Threshold
Section 5.3 (Lemma 5.3, `idealBeta_add_two`) and Section 2.1 (Theorems 2.7–2.8, Remark 2.9)
of `arXiv:2509.03697v1`. -/
@[expose] public section
namespace Papers.arxiv_2509_03697
open Filter Finset Function Asymptotics
open scoped BigOperators Topology
local notation "φ" => goldenRatioSq
local notation "tR" => tailR
local notation "μB" => baryMu
private alias mlml := mul_le_mul_of_nonneg_left
private alias mlmr := mul_le_mul_of_nonneg_right
private alias φPos := goldenRatioSq_pos
private alias φGt1 := one_lt_goldenRatioSq
private alias φGt2 := two_lt_goldenRatioSq
/-- Characteristic function $P(X) = X^{k+1} - \sum_{j=0}^k a_j X^j$ (Lemma 5.3, line 982). -/
def charFun {k : ℕ} (a : Fin (k + 1) → ℝ) (X : ℝ) : ℝ := X ^ (k + 1) - ∑ j : Fin (k + 1), a j * X ^
    j.1
local notation "cF" => charFun
/-- Normalized ratio $\sum_{j=0}^k a_j / x^{k + 1 - j}$ associated with `charFun a x`. -/
noncomputable def charRatio {k : ℕ} (a : Fin (k + 1) → ℝ) (x : ℝ) : ℝ := ∑ j : Fin (k + 1), a j / x
    ^ (k + 1 - j.1)
theorem charFun_eq_mul_one_sub_charRatio {k} (a : Fin (k + 1) → ℝ) {x} (hx : x ≠ 0) : cF a x = x ^
    (k + 1) * (1 - charRatio a x) := by
  rw [charFun, charRatio, mul_sub, mul_one, mul_sum]; congr 1; refine sum_congr rfl fun j _ ↦ ?_;
    have hpow : x ^ (k + 1) = x ^ (k + 1 - j.1) * x ^ j.1 :=
    (by rw [← pow_add, Nat.sub_add_cancel (by omega)]); rw [hpow, mul_div_left_comm,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hx), mul_comm]
theorem charFun_eq_zero_iff_charRatio_eq_one {k} (a : Fin (k + 1) → ℝ) {x} (hx : 0 < x) : cF a x = 0
    ↔ charRatio a x = 1 := by
  rw [charFun_eq_mul_one_sub_charRatio a hx.ne', mul_eq_zero, or_iff_right (pow_ne_zero _ hx.ne'),
    sub_eq_zero, eq_comm]
section CharFun
variable {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ j, 0 < a j)
include ha
theorem strictAntiOn_charRatio : StrictAntiOn (charRatio a) (Set.Ioi 0) := fun _ hx _ _ hxy ↦
    sum_lt_sum_of_nonempty univ_nonempty fun j _ ↦ div_lt_div_of_pos_left (ha j) (pow_pos hx _)
    (pow_lt_pow_left₀ hxy (le_of_lt hx) (by omega))
private lemma charFun_ub_pos : 0 < cF a (1 + ∑ j : Fin (k + 1), a j) := by
  set v := 1 + ∑ j : Fin (k + 1), a j; have hv1 : 1 < v :=
    (by linarith [sum_pos (fun j _ ↦ ha j) univ_nonempty]); rw [charFun, sub_pos]; exact (sum_le_sum
    fun j _ ↦ mlml (pow_le_pow_right₀ hv1.le (Nat.le_of_lt_succ j.2)) (ha j).le).trans_lt (by
      rw [← sum_mul, pow_succ']; exact mul_lt_mul_of_pos_right (by dsimp [v]; linarith) (pow_pos
        (by linarith) k))
theorem charFun_lt_zero_of_lt {x ρ₀ : ℝ} (hx : 0 < x) (hρ₀ : 0 < ρ₀) (hroot : cF a ρ₀ = 0) (hlt : x
    < ρ₀) : cF a x < 0 := by
  have hgt := ((charFun_eq_zero_iff_charRatio_eq_one a hρ₀).mp hroot) ▸ strictAntiOn_charRatio ha hx
    hρ₀ hlt; rw [charFun_eq_mul_one_sub_charRatio a hx.ne']; exact mul_neg_of_pos_of_neg (pow_pos hx
    _) (by linarith)
theorem charFun_pos_of_gt {x ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hroot : cF a ρ₀ = 0) (hgt : ρ₀ < x) : 0 < cF a
    x := by
  have hx : 0 < x := lt_trans hρ₀ hgt; have hlt := ((charFun_eq_zero_iff_charRatio_eq_one a hρ₀).mp
    hroot) ▸ strictAntiOn_charRatio ha hρ₀ hx hgt; rw [charFun_eq_mul_one_sub_charRatio a hx.ne'];
    exact mul_pos (pow_pos hx _) (by linarith)
/-- **Lemma 5.3 (part 1, line 982)**: `charFun a` has a unique positive root $\rho_0 > 0$. -/
theorem existsUnique_pos_root_charFun : ∃! ρ₀ : ℝ, 0 < ρ₀ ∧ cF a ρ₀ = 0 := by
  have hv : 0 ≤ 1 + ∑ j : Fin (k + 1), a j :=
    (by linarith [sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ (ha j).le]); have h0 : cF a 0 < 0 :=
    (by rw [charFun, zero_pow (by omega), zero_sub, Fin.sum_univ_succ]; simp [ha 0]); have hcont :
    Continuous (cF a) := (by unfold charFun; fun_prop); obtain ⟨ρ₀, hρ₀_mem, hρ₀_eq⟩ :=
    intermediate_value_Icc hv hcont.continuousOn ⟨h0.le, (charFun_ub_pos ha).le⟩; have hρ₀_pos : 0 <
    ρ₀ := (eq_or_lt_of_le hρ₀_mem.1).resolve_left fun h ↦ (by subst h; linarith); refine ⟨ρ₀,
    ⟨hρ₀_pos, hρ₀_eq⟩, fun y ⟨hy_pos, hy_eq⟩ ↦ ?_⟩; rcases lt_trichotomy y ρ₀ with hlt | rfl | hgt;
    { exfalso; linarith [charFun_lt_zero_of_lt ha hy_pos hρ₀_pos hρ₀_eq hlt] }; { rfl };
    { exfalso; linarith [charFun_pos_of_gt ha hρ₀_pos hρ₀_eq hgt] }
/-- **Lemma 5.3 (part 2, line 991)**: Complex roots $z \ne \rho_0$ satisfy $\|z\| < \rho_0$. -/
theorem norm_lt_pos_root_of_complex_root {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hroot : cF a ρ₀ = 0) {z : ℂ} (hz :
    z ^ (k + 1) = ∑ j : Fin (k + 1), (a j : ℂ) * z ^ j.1) (hne : z ≠ (ρ₀ : ℂ)) : ‖z‖ < ρ₀ := by
  have hnt (j : Fin (k + 1)) : ‖(a j : ℂ) * z ^ j.1‖ = a j * ‖z‖ ^ j.1 :=
    (by rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (ha j).le]); have htri : ‖z‖
    ^ (k + 1) ≤ ∑ j : Fin (k + 1), a j * ‖z‖ ^ j.1 :=
    (by rw [← norm_pow, hz, ← sum_congr rfl fun j _ ↦ hnt j]; exact norm_sum_le _ _); have hle : ‖z‖
    ≤ ρ₀ := (by
      by_contra! hgt; have hp := charFun_pos_of_gt ha hρ₀ hroot hgt; rw [charFun] at hp; linarith);
    refine (eq_or_lt_of_le hle).resolve_left fun heq ↦ hne ?_
  cases k with
  | zero =>
    have h := hroot; rw [charFun, sub_eq_zero] at h; rw [show z = (a 0 : ℂ)
      by simpa [Fin.sum_univ_one] using hz, show ρ₀ = a 0 by simpa [Fin.sum_univ_one] using h]
  | succ m =>
    let f : Fin (m + 2) → ℂ := fun j ↦ (a j : ℂ) * z ^ j.1; let j1 : Fin (m + 2) := Fin.succ 0; have
      hseq : ‖∑ j : Fin (m + 2), f j‖ = ∑ j : Fin (m + 2), ‖f j‖ := (by
        have h := hroot; rw [charFun] at h; rw [← hz, norm_pow, heq, show (∑ j : Fin (m + 2), ‖f j‖)
          = ρ₀ ^ (m + 2) by simp only [f, hnt, heq]; linarith]); rw [Fin.sum_univ_succ,
      Fin.sum_univ_succ, ← add_assoc, Fin.sum_univ_succ (f := fun j ↦ ‖f j‖), Fin.sum_univ_succ (f
      := fun j ↦ ‖f j.succ‖), ← add_assoc] at hseq; have heq01 : ‖f 0 + f j1‖ = ‖f 0‖ + ‖f j1‖ :=
      (by
        linarith [norm_add_le (f 0 + f j1) (∑ i : Fin m, f i.succ.succ), norm_sum_le Finset.univ
          (fun i : Fin m ↦ f i.succ.succ), norm_add_le (f 0) (f j1)]); have hf0 : f 0 = (a 0 : ℂ) :=
      (by simp [f]); have hf1 : f j1 = (a j1 : ℂ) * z := (by simp [f, j1]); have h1 : Complex.normSq
      (f 0 + f j1) = (a 0 + a j1 * ‖z‖) ^ 2 := (by
        rw [← Complex.sq_norm, heq01, hf0, hf1, norm_mul]; simp [Complex.norm_real, abs_of_pos (ha
          0), abs_of_pos (ha j1)]); have h2 : Complex.normSq (f 0 + f j1) = (a 0 + a j1 * z.re) ^ 2
      + (a j1 * z.im) ^ 2 := (by rw [hf0, hf1, Complex.normSq_apply]; simp [sq]); have hnsq : z.re ^
      2 + z.im ^ 2 = ‖z‖ ^ 2 := (by rw [Complex.sq_norm, Complex.normSq_apply]; ring); have hsub : 2
      * a 0 * a j1 * (z.re - ‖z‖) = 0 := (by linear_combination h1 - h2 - a j1 ^ 2 * hnsq); have hre
      : z.re = ‖z‖ := (by nlinarith [mul_pos (ha 0) (ha j1)]); have him : z.im = 0 :=
      sq_eq_zero_iff.mp (by nlinarith); apply Complex.ext <;> simp [hre, him, heq]
end CharFun
/-- Window minimum $m_n = \min_{0 \le j \le k} (\alpha_{n+j} / \rho_0^{n+j})$ (line 998). -/
noncomputable def recWindowMin (k : ℕ) (α : ℕ → ℝ) (ρ₀ : ℝ) (n : ℕ) : ℝ := Finset.univ.inf'
    univ_nonempty fun j : Fin (k + 1) ↦ α (n + j.1) / ρ₀ ^ (n + j.1)
/-- Window maximum $M_n = \max_{0 \le j \le k} (\alpha_{n+j} / \rho_0^{n+j})$ (line 998). -/
noncomputable def recWindowMax (k : ℕ) (α : ℕ → ℝ) (ρ₀ : ℝ) (n : ℕ) : ℝ := Finset.univ.sup'
    univ_nonempty fun j : Fin (k + 1) ↦ α (n + j.1) / ρ₀ ^ (n + j.1)
local notation "wMin" => recWindowMin
local notation "wMax" => recWindowMax
theorem recWindowMin_le_apply {k} (α ρ₀ n) (j : Fin (k + 1)) : wMin k α ρ₀ n ≤ α (n + j.1) / ρ₀ ^ (n
    + j.1) := inf'_le _ (mem_univ j)
private lemma apply_le_recWindowMax {k} (α ρ₀ n) (j : Fin (k + 1)) : α (n + j.1) / ρ₀ ^ (n + j.1) ≤
    wMax k α ρ₀ n := le_sup' (fun j : Fin (k + 1) ↦ α (n + j.1) / ρ₀ ^ (n + j.1)) (mem_univ j)
private lemma recWindowMin_le_self {k} (α ρ₀ n) : wMin k α ρ₀ n ≤ α n / ρ₀ ^ n :=
    by simpa using recWindowMin_le_apply (k := k) α ρ₀ n 0
private lemma self_le_recWindowMax {k} (α ρ₀ n) : α n / ρ₀ ^ n ≤ wMax k α ρ₀ n :=
    by simpa using apply_le_recWindowMax (k := k) α ρ₀ n 0
theorem recWindowMin_zero_pos {k : ℕ} {α : ℕ → ℝ} (hα0 : ∀ j : Fin (k + 1), 0 < α j.1) {ρ₀ : ℝ} (hρ₀
    : 0 < ρ₀) : 0 < wMin k α ρ₀ 0 := by
  rw [recWindowMin, lt_inf'_iff]; intro j _; simp [div_pos (hα0 j) (pow_pos hρ₀ j.1)]
private lemma sum_wt_one {k : ℕ} {a : Fin (k + 1) → ℝ} {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hroot : cF a ρ₀ = 0)
    : ∑ j : Fin (k + 1), a j * ρ₀ ^ j.1 / ρ₀ ^ (k + 1) = 1 := by
  rw [← sum_div, div_eq_one_iff_eq (pow_ne_zero _ hρ₀.ne')]; rw [charFun] at hroot; linarith
private lemma norm_step {k : ℕ} {a : Fin (k + 1) → ℝ} {α : ℕ → ℝ} (hα : ∀ n, α (n + k + 1) = ∑ j :
    Fin (k + 1), a j * α (n + j.1)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (n : ℕ) : α (n + k + 1) / ρ₀ ^ (n + k +
    1) = ∑ j : Fin (k + 1), (a j * ρ₀ ^ j.1 / ρ₀ ^ (k + 1)) * (α (n + j.1) / ρ₀ ^ (n + j.1)) := by
  rw [hα n, sum_div]; refine sum_congr rfl fun j _ ↦ ?_; have := pow_ne_zero n hρ₀.ne'; have :=
    pow_ne_zero j.1 hρ₀.ne'; have := pow_ne_zero (k + 1) hρ₀.ne'; rw [show ρ₀ ^ (n + k + 1) = ρ₀ ^ n
    * ρ₀ ^ (k + 1) by rw [add_assoc, pow_add], pow_add ρ₀ n j.1]; field_simp
section RecWindow
variable {k : ℕ} {a : Fin (k + 1) → ℝ} (ha : ∀ j, 0 < a j) {α : ℕ → ℝ} (hα : ∀ n, α (n + k + 1) = ∑
    j : Fin (k + 1), a j * α (n + j.1)) {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (hroot : cF a ρ₀ = 0)
include ha hα hρ₀ hroot
theorem recWindowMin_le_next (n : ℕ) : wMin k α ρ₀ n ≤ α (n + k + 1) / ρ₀ ^ (n + k + 1) := by
  rw [norm_step hα hρ₀ n, ← mul_one (recWindowMin k α ρ₀ n), ← sum_wt_one hρ₀ hroot, mul_comm,
    sum_mul]; exact sum_le_sum fun j _ ↦ mlml (recWindowMin_le_apply α ρ₀ n j) (div_nonneg
    (mul_nonneg (ha j).le (pow_nonneg hρ₀.le _)) (pow_nonneg hρ₀.le _))
theorem next_le_recWindowMax (n : ℕ) : α (n + k + 1) / ρ₀ ^ (n + k + 1) ≤ wMax k α ρ₀ n := by
  rw [norm_step hα hρ₀ n, ← mul_one (recWindowMax k α ρ₀ n), ← sum_wt_one hρ₀ hroot, mul_comm,
    sum_mul]; exact sum_le_sum fun j _ ↦ mlml (apply_le_recWindowMax α ρ₀ n j) (div_nonneg
    (mul_nonneg (ha j).le (pow_nonneg hρ₀.le _)) (pow_nonneg hρ₀.le _))
theorem monotone_recWindowMin : Monotone (wMin k α ρ₀) := by
  refine monotone_nat_of_le_succ fun n ↦ Finset.le_inf' univ_nonempty _ fun j _ ↦ ?_; rcases
    lt_or_eq_of_le (Nat.le_of_lt_succ j.2) with hlt | heq; {
      rw [show n + 1 + j.1 = n + (j.1 + 1) by omega]; exact recWindowMin_le_apply α ρ₀ n ⟨_,
        by omega⟩ };
    { rw [show n + 1 + j.1 = n + k + 1 by omega]; exact recWindowMin_le_next ha hα hρ₀ hroot n }
theorem antitone_recWindowMax : Antitone (wMax k α ρ₀) := by
  refine antitone_nat_of_succ_le fun n ↦ sup'_le univ_nonempty _ fun j _ ↦ ?_; rcases lt_or_eq_of_le
    (Nat.le_of_lt_succ j.2) with hlt | heq; {
      rw [show n + 1 + j.1 = n + (j.1 + 1) by omega]; exact apply_le_recWindowMax α ρ₀ n ⟨_,
        by omega⟩ };
    { rw [show n + 1 + j.1 = n + k + 1 by omega]; exact next_le_recWindowMax ha hα hρ₀ hroot n }
/-- Two-sided geometric bounds $m_0 \rho_0^n \le \alpha_n \le M_0 \rho_0^n$ (line 998). -/
theorem recWindowMin_zero_mul_pow_le_and_le_recWindowMax_zero_mul_pow (n : ℕ) : wMin k α ρ₀ 0 * ρ₀ ^
    n ≤ α n ∧ α n ≤ wMax k α ρ₀ 0 * ρ₀ ^ n := ⟨(le_div_iff₀ (pow_pos hρ₀ n)).mp (le_trans
    (monotone_recWindowMin ha hα hρ₀ hroot (Nat.zero_le n)) (recWindowMin_le_self α ρ₀ n)),
    (div_le_iff₀ (pow_pos hρ₀ n)).mp (le_trans (self_le_recWindowMax α ρ₀ n) (antitone_recWindowMax
    ha hα hρ₀ hroot (Nat.zero_le n)))⟩
private lemma wt_step_le (n s : ℕ) (jStar : Fin (k + 1)) : (a jStar * ρ₀ ^ jStar.1 / ρ₀ ^ (k + 1)) *
    (α (n + s + jStar.1) / ρ₀ ^ (n + s + jStar.1) - wMin k α ρ₀ n) ≤ α (n + s + k + 1) / ρ₀ ^ (n + s
    + k + 1) - wMin k α ρ₀ n := by
  have hstep := norm_step hα hρ₀ (n + s); have hsum1 := sum_wt_one hρ₀ hroot; rw [show α (n + s + k
    + 1) / ρ₀ ^ (n + s + k + 1) - recWindowMin k α ρ₀ n = ∑ j : Fin (k + 1), (a j * ρ₀ ^ j.1 / ρ₀ ^
    (k + 1)) * (α (n + s + j.1) / ρ₀ ^ (n + s + j.1) - wMin k α ρ₀ n)
    by simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum1, one_mul, hstep]]; refine single_le_sum
    (fun j _ ↦ mul_nonneg (div_nonneg (mul_nonneg (ha j).le (pow_nonneg hρ₀.le _)) (pow_nonneg
    hρ₀.le _)) (sub_nonneg.mpr (le_trans (monotone_recWindowMin ha hα hρ₀ hroot (Nat.le_add_right n
    s)) (recWindowMin_le_apply α ρ₀ (n + s) j)))) (mem_univ jStar)
/-- **Lemma 5.3 (`\label{lemma:recurrentsequence}`, lines 975–1000)**:
$\alpha_n / \rho_0^n \to C > 0$. -/
theorem exists_pos_tendsto_div_pow_pos_root (hα0 : ∀ j : Fin (k + 1), 0 < α j.1) : ∃ C : ℝ, wMin k α
    ρ₀ 0 ≤ C ∧ 0 < C ∧ Tendsto (fun n ↦ α n / ρ₀ ^ n) atTop (𝓝 C) := by
  set m := wMin k α ρ₀; set M := wMax k α ρ₀; have hm := monotone_recWindowMin ha hα hρ₀ hroot; have
    hM := antitone_recWindowMax ha hα hρ₀ hroot; have hdn (n : ℕ) : 0 ≤ M n - m n := sub_nonneg.mpr
    ((recWindowMin_le_self α ρ₀ n).trans (self_le_recWindowMax α ρ₀ n)); let w : Fin (k + 1) → ℝ :=
    fun j ↦ a j * ρ₀ ^ j.1 / ρ₀ ^ (k + 1); have hwp (j : Fin (k + 1)) : 0 < w j := div_pos (mul_pos
    (ha j) (pow_pos hρ₀ _)) (pow_pos hρ₀ _); let δ := Finset.univ.inf' univ_nonempty w; have hδp : 0
    < δ := (lt_inf'_iff _).mpr fun j _ ↦ hwp j; have hδl (j : Fin (k + 1)) : δ ≤ w j := inf'_le _
    (mem_univ j); have hδ1 : δ ≤ 1 := (by
      have h0 := single_le_sum (fun j _ ↦ (hwp j).le) (mem_univ (0 : Fin (k + 1))); rw [sum_wt_one
        hρ₀ hroot] at h0; exact (hδl 0).trans h0)
  have hsr (n r : ℕ) : δ ^ (r + 1) * (M n - m n) ≤ α (n + k + 1 + r) / ρ₀ ^ (n + k + 1 + r) - m n :=
    by
    induction r with
    | zero =>
      obtain ⟨jS, _, hjS⟩ := exists_mem_eq_sup' univ_nonempty (fun j : Fin (k + 1) ↦ α (n + j.1) /
        ρ₀ ^ (n + j.1)); have h1 := wt_step_le ha hα hρ₀ hroot n 0 jS; simp only [add_zero] at h1 ⊢;
        change w jS * (_ - m n) ≤ _ - m n at h1; have hMx : M n = α (n + jS.1) / ρ₀ ^ (n + jS.1) :=
        hjS; rw [← hMx] at h1; simpa using (mlmr (hδl jS) (hdn n)).trans h1
    | succ r ih =>
      let jL : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩; have h1 := wt_step_le ha hα hρ₀ hroot n (r +
        1) jL; rw [show n + (r + 1) + jL.1 = n + k + 1 + r
        by dsimp [jL]; omega, show n + k + 1 + r + 1 = n + k + 1 + (r + 1) by omega] at h1; have
        hge0 : 0 ≤ α (n + k + 1 + r) / ρ₀ ^ (n + k + 1 + r) - m n := (by
          have h := (hm (Nat.le_add_right n (k + 1 + r))).trans (recWindowMin_le_self α ρ₀ (n + (k +
            1 + r))); rw [show n + (k + 1 + r) = n + k + 1 + r by omega] at h; linarith); rw
        [pow_succ', mul_assoc]; exact (mlml ih hδp.le).trans ((mlmr (hδl jL) hge0).trans h1)
  have hms (n : ℕ) : m n + δ ^ (k + 1) * (M n - m n) ≤ m (n + k + 1) := Finset.le_inf' univ_nonempty
    _ fun j _ ↦ (by
      linarith [(mlmr (pow_le_pow_of_le_one hδp.le hδ1 (by omega : j.1 + 1 ≤ k + 1)) (hdn n)).trans
        (hsr n j.1)]); have hr0 : 0 ≤ 1 - δ ^ (k + 1) := sub_nonneg.mpr (pow_le_one₀ hδp.le hδ1)
  have hcm (q : ℕ) : M ((k + 1) * q) - m ((k + 1) * q) ≤ (1 - δ ^ (k + 1)) ^ q * (M 0 - m 0) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show (k + 1) * (q + 1) = (k + 1) * q + k + 1 by ring, pow_succ', mul_assoc]; linarith [hM
        (by omega : (k + 1) * q ≤ (k + 1) * q + k + 1), hms ((k + 1) * q), mlml ih hr0]
  have hdt : Tendsto (fun n : ℕ ↦ n / (k + 1)) atTop atTop := tendsto_atTop.mpr fun b ↦
    eventually_atTop.mpr ⟨(k + 1) * b, fun n hn ↦ (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr
    (by linarith)⟩; have hgt : Tendsto (fun n ↦ M n - m n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 (sub_lt_self 1 (pow_pos hδp (k +
        1)))).comp hdt).mul_const (M 0 - m 0)) hdn fun n ↦ (sub_le_sub (hM (Nat.mul_div_le n (k +
    1))) (hm (Nat.mul_div_le n (k + 1)))).trans (hcm (n / (k + 1))); have hmb : BddAbove (Set.range
    m) := ⟨M 0, by rintro _ ⟨n, rfl⟩; exact (sub_nonneg.mp (hdn n)).trans (hM (Nat.zero_le n))⟩; set
    C := ⨆ n, m n; have hmt : Tendsto m atTop (𝓝 C) := tendsto_atTop_ciSup hm hmb; have hMt :
    Tendsto M atTop (𝓝 C) :=
    (by rw [show M = fun n ↦ m n + (M n - m n) by ext n; ring]; simpa using hmt.add hgt); exact ⟨C,
    le_ciSup hmb 0, (recWindowMin_zero_pos hα0 hρ₀).trans_le (le_ciSup hmb 0),
    tendsto_of_tendsto_of_tendsto_of_le_of_le hmt hMt (recWindowMin_le_self α ρ₀)
    (self_le_recWindowMax α ρ₀)⟩
end RecWindow
/-- Elementary lower bound $\frac{k(j - k)}{j} \le x_k (1 - x_k / x_j)$ (lines 1010–1014). -/
theorem div_mul_sub_le_cast_mul_one_sub_div {x : ℕ → ℤ} (hx : IsTrapSeq x) {k j : ℕ} (hk : 1 ≤ k)
    (hkj : k < j) : ((k : ℝ) * ((j : ℝ) - (k : ℝ))) / (j : ℝ) ≤ (x k : ℝ) * (1 - (x k : ℝ) / (x j :
    ℝ)) := by
  have hxk : (k : ℝ) ≤ x k := (by exact_mod_cast hx.le_self hk); have hxj : (x k : ℝ) + ((j : ℝ) -
    k) ≤ x j := (by exact_mod_cast hx.add_sub_le hk hkj.le); have hj : (0 : ℝ) < j :=
    Nat.cast_pos.mpr (by omega); have hxjp : (0 : ℝ) < x j := hx.cast_pos (by omega); rw
    [one_sub_div hxjp.ne', ← mul_div_assoc, div_le_div_iff₀ hj hxjp]; let u := (x k : ℝ) - k; let v
    := (x j : ℝ) - x k - ((j : ℝ) - k); have hu : 0 ≤ u := sub_nonneg.mpr hxk; have hv : 0 ≤ v :=
    (by dsimp [v]; linarith); have : 0 ≤ (k : ℝ) ^ 2 * v + u * ((j : ℝ) - k) ^ 2 + u * v * j :=
    (by positivity); dsimp [u, v] at this; linarith
theorem sum_mul_sub_div_mul_tailR_sub_le {x : ℕ → ℤ} (hx : IsTrapSeq x) {n k : ℕ} (hk : 1 ≤ k) (hkn
    : k < n) : ∑ j ∈ Icc (k + 1) n, (((k : ℝ) * ((j : ℝ) - (k : ℝ))) / (j : ℝ)) * (tR x n (j - 1) -
    tR x n j) ≤ tR x n (k - 1) - tR x n k := by
  rw [tailR_sub_succ x hk hkn.le, baryMu_eq_sum hx hk hkn, mul_sum]; refine sum_le_sum fun j hj ↦
    ?_; rw [mem_Icc] at hj; rw [tailR_sub_succ x (by omega) hj.2, ← mul_assoc, mul_comm (x k : ℝ),
    mul_assoc, mul_comm (μB x n j)]; exact mlmr (div_mul_sub_le_cast_mul_one_sub_div hx hk
    (by omega)) (hx.baryMu_nonneg n j)
private lemma icc_succ_top {a b : ℕ} (h : a ≤ b + 1) : Icc a (b + 1) = insert (b + 1) (Icc a b) :=
    by
  ext j; simp only [mem_Icc, mem_insert]; omega
private lemma sum_sbp_aux (R : ℕ → ℝ) {k m : ℕ} (hkm : k ≤ m) : ∑ j ∈ Icc (k + 1) m, (((k : ℝ) * (j
    - k)) / j) * (R (j - 1) - R j) = (∑ j ∈ Icc k m, ((k : ℝ) ^ 2 / (j * (j + 1))) * R j) - (((k :
    ℝ) * (m + 1 - k)) / (m + 1)) * R m := by
  induction m, hkm using Nat.le_induction with
  | base =>
    rw [Icc_eq_empty (by omega), sum_empty, Icc_self, sum_singleton]; by_cases hk0 : (k : ℝ) = 0;
      { simp [hk0] }; { have : (k : ℝ) + 1 ≠ 0 := (by positivity); field_simp; ring }
  | succ m hkm ih =>
    rw [icc_succ_top (by omega), sum_insert (by simp), icc_succ_top (by omega), sum_insert
      (by simp), ih]; simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; have : (m : ℝ) + 1
      ≠ 0 := (by positivity); have : (m : ℝ) + 1 + 1 ≠ 0 := (by positivity); field_simp; ring
theorem sum_mul_sub_div_mul_tailR_sub_eq_sum_sq_div (x : ℕ → ℤ) {n k : ℕ} (hkn : k ≤ n) : ∑ j ∈ Icc
    (k + 1) n, (((k : ℝ) * ((j : ℝ) - (k : ℝ))) / (j : ℝ)) * (tR x n (j - 1) - tR x n j) = ∑ j ∈ Icc
    k n, ((k : ℝ) ^ 2 / ((j : ℝ) * ((j : ℝ) + 1))) * tR x n j := by
  rw [sum_sbp_aux (tailR x n) hkn, tailR_self, mul_zero, sub_zero]
/-- **Inequality (17) (`\eqref{eq:inequalityR_k}`, line 1019)**: lower bound on $R_{k-1} - R_k$. -/
theorem tailR_sub_ge_sum_sq_div {x : ℕ → ℤ} (hx : IsTrapSeq x) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    : ∑ j ∈ Icc k n, ((k : ℝ) ^ 2 / ((j : ℝ) * ((j : ℝ) + 1))) * tR x n j ≤ tR x n (k - 1) - tR x n
    k := by
  rcases eq_or_lt_of_le hkn with rfl | hlt; {
      rw [Icc_self, sum_singleton, tailR_self, mul_zero, sub_zero]; exact hx.tailR_nonneg k (k - 1)
        }; {
      rw [← sum_mul_sub_div_mul_tailR_sub_eq_sum_sq_div x hkn]; exact
        sum_mul_sub_div_mul_tailR_sub_le hx hk hlt }
/-- Auxiliary truncated recurrence sequence $\alpha_m$ (`alphaSeq κ lam m`, lines 1061–1064). -/
noncomputable def alphaSeq (κ : ℕ) (lam : ℝ) : ℕ → ℝ
  | 0 => 1
  | m + 1 =>
      have : m < m + 1 := Nat.lt_succ_self m; alphaSeq κ lam m + lam * ∑ j : Fin (m + 1), if m - κ ≤
        j.1 then alphaSeq κ lam j.1 else 0
termination_by m => m
local notation "αSeq" => alphaSeq
@[simp] theorem alphaSeq_zero (κ lam) : αSeq κ lam 0 = 1 := by rw [alphaSeq]
theorem alphaSeq_succ (κ lam m) : αSeq κ lam (m + 1) = αSeq κ lam m + lam * ∑ j ∈ Icc (m - κ) m,
    αSeq κ lam j := by
  rw [alphaSeq]; congr 2; rw [Fin.sum_univ_eq_sum_range (fun j ↦ if m - κ ≤ j then alphaSeq κ lam j
    else 0) (m + 1), ← sum_filter]; refine sum_congr
    (by ext j; simp only [mem_filter, mem_range, mem_Icc]; omega) fun _ _ ↦ rfl
theorem one_le_alphaSeq (κ) {lam} (hlam : 0 ≤ lam) (m : ℕ) : 1 ≤ αSeq κ lam m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [alphaSeq_succ]; have hsum : 0 ≤ lam * ∑ j ∈ Icc (m - κ) m, αSeq κ lam j := mul_nonneg hlam
        (sum_nonneg fun j hj ↦ le_trans zero_le_one (ih j (by have := (mem_Icc.mp hj).2; omega)));
        linarith [ih m (Nat.lt_succ_self m)]
theorem alphaSeq_pos (κ) {lam} (hlam : 0 ≤ lam) (m : ℕ) : 0 < αSeq κ lam m := lt_of_lt_of_le
    zero_lt_one (one_le_alphaSeq κ hlam m)
section AlphaTailR
variable {x : ℕ → ℤ} (hx : IsTrapSeq x) {κ k₀ p n k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (hk₀1 : 1 ≤ k₀)
    (hk₀ : ∀ m ≥ k₀, lam ≤ (m : ℝ) ^ 2 / (((m : ℝ) + (κ : ℝ)) * ((m : ℝ) + (κ : ℝ) + 1)))
include hx hk₀1 hk₀
theorem tailR_add_mul_sum_le_tailR_pred (hkp : k₀ ≤ k) (hkp' : k ≤ p) (hpn : p ≤ n) : tR x n k + lam
    * ∑ j ∈ Icc k (min (k + κ) p), tR x n j ≤ tR x n (k - 1) := by
  rw [← le_sub_iff_add_le', mul_sum]; refine le_trans ?_ (tailR_sub_ge_sum_sq_div hx (le_trans hk₀1
    hkp) (le_trans hkp' hpn)); refine le_trans (sum_le_sum fun j hj ↦ ?_)
    (sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by rw [mem_Icc] at hj ⊢; omega) fun j _ _ ↦
    mul_nonneg (by positivity) (hx.tailR_nonneg n j)); rw [mem_Icc] at hj; have hj_le : (j : ℝ) ≤ (k
    : ℝ) + (κ : ℝ) := (by exact_mod_cast le_trans hj.2 (min_le_left _ _)); have hj_pos : 0 < (j : ℝ)
    := Nat.cast_pos.mpr (le_trans (le_trans hk₀1 hkp) hj.1); exact mlmr (le_trans (hk₀ k hkp)
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (mul_le_mul hj_le (by linarith)
    (by positivity) (by positivity)))) (hx.tailR_nonneg n j)
include hlam
theorem alphaSeq_mul_tailR_le_tailR_sub (hkp : k₀ ≤ p) (hpn : p ≤ n) {m : ℕ} (hm : m ≤ p - k₀ + 1) :
    αSeq κ lam m * tR x n p ≤ tR x n (p - m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hstep := tailR_add_mul_sum_le_tailR_pred hx hk₀1 hk₀ (by omega : k₀ ≤ p - m) (Nat.sub_le
        p m) hpn; rw [show p - m - 1 = p - (m + 1) by omega] at hstep; rw [alphaSeq_succ, add_mul,
        mul_assoc]; have hbij : ∑ j ∈ Icc (m - κ) m, tR x n (p - j) = ∑ r ∈ Icc (p - m) (min (p - m
        + κ) p), tR x n r := sum_bij (fun (j : ℕ) _ ↦ p - j) (fun j hj ↦
        by rw [mem_Icc] at hj ⊢; omega) (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [mem_Icc] at hj₁ hj₂; omega)
        (fun r hr ↦
        by rw [mem_Icc] at hr; exact ⟨p - r, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦
        rfl); have hsum : (∑ j ∈ Icc (m - κ) m, αSeq κ lam j) * tR x n p ≤ ∑ r ∈ Icc (p - m) (min (p
        - m + κ) p), tR x n r := (by
          rw [sum_mul, ← hbij]; exact sum_le_sum fun j hj ↦ ih j
            (by have := (mem_Icc.mp hj).2; omega) (by have := (mem_Icc.mp hj).2; omega)); linarith
        [ih m (Nat.lt_succ_self m) (by omega), mlml hsum hlam]
/-- Uniform upper bound $R_p^{(n)} \le 1 / \alpha_{p - k_0 + 1}$ (equation (19), line 1084). -/
theorem tailR_le_one_div_alphaSeq (hkp : k₀ ≤ p) (hpn : p ≤ n) : tR x n p ≤ 1 / αSeq κ lam (p - k₀ +
    1) := by
  rw [le_div_iff₀ (alphaSeq_pos κ hlam _), mul_comm]; exact le_trans
    (alphaSeq_mul_tailR_le_tailR_sub hx hlam hk₀1 hk₀ hkp hpn le_rfl) (hx.tailR_le_one (by omega) _)
end AlphaTailR
/-- Coefficient vector $a_j = \lambda + \delta_{j, \kappa}$ for `alphaSeq κ lam` (line 1072). -/
def alphaCoeff (κ : ℕ) (lam : ℝ) (j : Fin (κ + 1)) : ℝ := if j.1 = κ then 1 + lam else lam
local notation "αCoeff" => alphaCoeff
theorem alphaCoeff_pos (κ) {lam} (hlam : 0 < lam) (j : Fin (κ + 1)) : 0 < αCoeff κ lam j :=
    by dsimp [alphaCoeff]; split_ifs <;> linarith
private lemma sum_αCoeff (κ : ℕ) (lam : ℝ) (g : ℕ → ℝ) : ∑ j : Fin (κ + 1), αCoeff κ lam j * g j.1 =
    g κ + lam * ∑ j ∈ Finset.range (κ + 1), g j := by
  rw [Fin.sum_univ_castSucc, ← Fin.sum_univ_eq_sum_range, mul_sum, Fin.sum_univ_castSucc]; have hlt
    (x : Fin κ) : (x : ℕ) ≠ κ := ne_of_lt x.2; simp [alphaCoeff, hlt]; ring
theorem alphaSeq_rec (κ lam n) : αSeq κ lam (n + κ + 1) = ∑ j : Fin (κ + 1), αCoeff κ lam j * αSeq κ
    lam (n + j.1) := by
  rw [alphaSeq_succ, Nat.add_sub_cancel n κ, sum_αCoeff (g := fun j ↦ αSeq κ lam (n + j)), ←
    Fin.sum_univ_eq_sum_range]; congr 2; refine sum_bij (fun (r : ℕ) (hr : r ∈ Icc n (n + κ)) ↦ (⟨r
    - n, by rw [mem_Icc] at hr; omega⟩ : Fin (κ + 1))) (fun _ _ ↦ mem_univ _) (fun _ h1 _ h2 h ↦
    by have := congr_arg Fin.val h; rw [mem_Icc] at h1 h2; dsimp at this; omega) (fun j _ ↦ ⟨n +
    j.1, mem_Icc.mpr ⟨by omega, by omega⟩, by ext; dsimp; omega⟩) (fun r hr ↦
    by rw [mem_Icc] at hr; dsimp; rw [Nat.add_sub_of_le hr.1])
theorem charFun_alphaCoeff (κ lam X) : cF (αCoeff κ lam) X = X ^ (κ + 1) - X ^ κ - lam * ∑ j ∈
    Finset.range (κ + 1), X ^ j := by
  rw [charFun, sum_αCoeff (g := fun j ↦ X ^ j)]; ring
private lemma mul_geom_sum (X : ℝ) (m : ℕ) : (X - 1) * ∑ j ∈ Finset.range (m + 1), X ^ j = X ^ (m +
    1) - 1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
theorem sub_one_mul_charFun_alphaCoeff (κ lam X) : (X - 1) * cF (αCoeff κ lam) X = X ^ κ * (X ^ 2 -
    (2 + lam) * X + 1) + lam := by
  rw [charFun_alphaCoeff]; have h := mul_geom_sum X κ; rw [pow_succ] at h ⊢; linear_combination -lam
    * h
/-- Unique positive root $\phi_{\kappa,\lambda} > 0$ of `charFun (alphaCoeff κ lam)` (l. 1089). -/
noncomputable def phiKappaLambda (κ : ℕ) (lam : ℝ) : ℝ := if hlam : 0 < lam then
    (existsUnique_pos_root_charFun (alphaCoeff_pos κ hlam)).choose else 1
local notation "φKL" => phiKappaLambda
theorem phiKappaLambda_pos (κ) {lam} (hlam : 0 < lam) : 0 < φKL κ lam := by
  rw [phiKappaLambda, dite_eq_left hlam]; exact (existsUnique_pos_root_charFun (alphaCoeff_pos κ
    hlam)).choose_spec.1.1
theorem charFun_alphaCoeff_phiKappaLambda (κ) {lam} (hlam : 0 < lam) : cF (αCoeff κ lam) (φKL κ lam)
    = 0 := by
  rw [phiKappaLambda, dite_eq_left hlam]; exact (existsUnique_pos_root_charFun (alphaCoeff_pos κ
    hlam)).choose_spec.1.2
/-- Characteristic equation $\phi_{\kappa,\lambda}^2 - (2+\lambda)\phi_{\kappa,\lambda} + 1$. -/
theorem phiKappaLambda_sq_sub_eq (κ) {lam} (hlam : 0 < lam) : φKL κ lam ^ 2 - (2 + lam) * φKL κ lam
    + 1 = - lam / φKL κ lam ^ κ := by
  have hid := sub_one_mul_charFun_alphaCoeff κ lam (φKL κ lam); rw
    [charFun_alphaCoeff_phiKappaLambda κ hlam, mul_zero] at hid; rw [eq_div_iff (pow_ne_zero κ
    (phiKappaLambda_pos κ hlam).ne')]; linarith
private lemma quad_neg {ρ' : ℝ} (h1 : 1 < ρ') (h2 : ρ' < φ) : ρ' ^ 2 - 3 * ρ' + 1 < 0 := by
  rw [show ρ' ^ 2 - 3 * ρ' + 1 = (ρ' - (3 - goldenRatioSq)) * (ρ' - goldenRatioSq) + (φ ^ 2 - 3 * φ
    + 1) by ring, goldenRatioSq_sq_sub_three_mul_add_one, add_zero]; exact mul_neg_of_pos_of_neg
    (by linarith [φGt2]) (by linarith)
private lemma bernoulli_le {r : ℝ} (hr : 1 ≤ r) : ∀ m : ℕ, 1 + (m : ℝ) * (r - 1) ≤ r ^ m
  | 0 => (by simp)
  | m + 1 => by
    rw [pow_succ, Nat.cast_add, Nat.cast_one]; have hih := bernoulli_le hr m; have : 0 ≤ (m : ℝ) *
      (r - 1) ^ 2 := (by positivity); exact le_trans
      (by linarith : 1 + ((m : ℝ) + 1) * (r - 1) ≤ (1 + (m : ℝ) * (r - 1)) * r) (mlmr hih
      (by linarith))
/-- For $1 < \rho' < \phi$, $\exists \kappa \ge 1, \lambda \in (0,1), c > 0$ with
$\rho' < \phi_{\kappa,\lambda}$ and $c (\rho')^m \le \alpha_m$. -/
theorem exists_kappa_lam_lt_phiKappaLambda {ρ' : ℝ} (h1 : 1 < ρ') (h2 : ρ' < φ) : ∃ (κ : ℕ) (lam c :
    ℝ), 1 ≤ κ ∧ 0 < lam ∧ lam < 1 ∧ ρ' < φKL κ lam ∧ 0 < c ∧ ∀ m : ℕ, c * ρ' ^ m ≤ αSeq κ lam m :=
    by
  have hneg := quad_neg h1 h2; set ε := -(ρ' ^ 2 - 3 * ρ' + 1); have hεp : 0 < ε :=
    (by dsimp [ε]; linarith); set lam := 1 - ε / (2 * ρ'); have hlp : 0 < lam := (by
      dsimp [lam]; rw [sub_pos, div_lt_one (by linarith)]; have := sq_pos_of_pos
        (by linarith : 0 < ρ' - 1); dsimp [ε]; linarith); have hll : lam < 1 := sub_lt_self 1
    (div_pos hεp (by linarith)); have hquad : ρ' ^ 2 - (2 + lam) * ρ' + 1 = -(ε / 2) :=
    (by dsimp [lam, ε]; field_simp; ring); obtain ⟨κ0, hκ0⟩ := exists_nat_gt (2 / (ε * (ρ' - 1)));
    set κ := κ0 + 1; have hpw : 2 / ε < ρ' ^ κ := (by
      have hκg := lt_trans hκ0 (by exact_mod_cast Nat.lt_succ_self κ0 : (κ0 : ℝ) < κ); rw
        [div_lt_iff₀ (mul_pos hεp (by linarith))] at hκg; have : 2 / ε < (κ : ℝ) * (ρ' - 1) :=
        (by rw [div_lt_iff₀ hεp]; linarith); linarith [bernoulli_le h1.le κ]); have hcn : cF (αCoeff
    κ lam) ρ' < 0 := (by
      have hp : (ρ' - 1) * cF (αCoeff κ lam) ρ' < 0 :=
        (by rw [sub_one_mul_charFun_alphaCoeff, hquad]; have := (div_lt_iff₀ hεp).mp hpw; linarith);
        exact ((mul_neg_iff.mp hp).resolve_right (fun h ↦ by linarith)).2); have hlt : ρ' < φKL κ
    lam := (by
      by_contra! hge; rcases eq_or_lt_of_le hge with heq | hgt;
        { rw [← heq, charFun_alphaCoeff_phiKappaLambda κ hlp] at hcn; linarith }; {
          linarith [charFun_pos_of_gt (alphaCoeff_pos κ hlp) (phiKappaLambda_pos κ hlp)
            (charFun_alphaCoeff_phiKappaLambda κ hlp) hgt] }); set c := wMin κ (αSeq κ lam) (φKL κ
        lam) 0; have hc : 0 < c := recWindowMin_zero_pos (fun j ↦ alphaSeq_pos κ hlp.le j.1)
        (phiKappaLambda_pos κ hlp); exact ⟨κ, lam, c, Nat.succ_pos κ0, hlp, hll, hlt, hc, fun m ↦
        (mlml (pow_le_pow_left₀ (by linarith) hlt.le m) hc.le).trans
        (recWindowMin_zero_mul_pow_le_and_le_recWindowMax_zero_mul_pow (alphaCoeff_pos κ hlp)
        (alphaSeq_rec κ lam) (phiKappaLambda_pos κ hlp) (charFun_alphaCoeff_phiKappaLambda κ hlp)
        m).1⟩
/-- Uniform geometric upper bound $R_p^{(n)} \le C' / (\rho')^p$ (Section 5.3, line 1120). -/
theorem exists_tailR_le_div_pow {ρ' : ℝ} (h1 : 1 < ρ') (h2 : ρ' < φ) : ∃ C' : ℝ, 0 < C' ∧ ∀ {x : ℕ →
    ℤ}, IsTrapSeq x → ∀ {n p : ℕ}, 1 ≤ p → p ≤ n → tR x n p ≤ C' / ρ' ^ p := by
  obtain ⟨κ, lam, c, _, hlp, hll, _, hc, hα⟩ := exists_kappa_lam_lt_phiKappaLambda h1 h2; let B : ℝ
    := (2 * (κ : ℝ) + 1) + (κ : ℝ) * ((κ : ℝ) + 1); obtain ⟨kr, hkr⟩ := exists_nat_gt (B / (1 -
    lam)); set k₀ := kr + 1; have hkc (m : ℕ) (hm : k₀ ≤ m) : lam ≤ (m : ℝ) ^ 2 / (((m : ℝ) + (κ :
    ℝ)) * ((m : ℝ) + (κ : ℝ) + 1)) := (by
      have hm1 : (1 : ℝ) ≤ m := (by exact_mod_cast le_trans (Nat.succ_pos kr) hm); have hmg : B / (1
        - lam) < m := lt_of_lt_of_le hkr (by exact_mod_cast le_trans (Nat.le_succ kr) hm); rw
        [div_lt_iff₀ (sub_pos.mpr hll)] at hmg; rw [le_div_iff₀ (by positivity)]; have hden : ((m :
        ℝ) + κ) * (m + κ + 1) ≤ m ^ 2 + B * m := (by
          dsimp [B]; nlinarith [le_mul_of_one_le_right (by positivity : 0 ≤ (κ : ℝ) * (κ + 1))
            hm1]); nlinarith [mlml hden hlp.le, mul_le_of_le_one_left (by positivity : 0 ≤ B * m)
        hll.le]); set C' := max 1 (ρ' ^ (k₀ - 1) / c) * ρ' ^ k₀; refine ⟨C', mul_pos (lt_of_lt_of_le
    zero_lt_one (le_max_left _ _)) (pow_pos (by linarith) k₀), fun {x} hx {n p} hp1 hpn ↦ ?_⟩;
    by_cases hkp : k₀ ≤ p; {
      refine ((tailR_le_one_div_alphaSeq hx hlp.le (Nat.succ_pos kr) hkc hkp hpn).trans
        (one_div_le_one_div_of_le (mul_pos hc (pow_pos (by linarith) _)) (hα (p - k₀ + 1)))).trans
        ?_; have heq : ρ' ^ (k₀ - 1) / c / ρ' ^ p = 1 / (c * ρ' ^ (p - k₀ + 1)) := (by
          nth_rw 1 [show p = (k₀ - 1) + (p - k₀ + 1) by omega]; rw [pow_add]; have := pow_ne_zero
            (k₀ - 1) (by linarith : ρ' ≠ 0); have := pow_ne_zero (p - k₀ + 1)
            (by linarith : ρ' ≠ 0); have := hc.ne'; field_simp); have hC' : ρ' ^ (k₀ - 1) / c ≤ C'
        := (by
          have := mlml (one_le_pow₀ (n := k₀) h1.le) (zero_le_one.trans (le_max_left 1 (ρ' ^ (k₀ -
            1) / c))); linarith [le_max_right 1 (ρ' ^ (k₀ - 1) / c)]); rw [← heq]; exact
        div_le_div_of_nonneg_right hC' (pow_nonneg (by linarith) p) }; {
      refine (hx.tailR_le_one (hp1.trans hpn) p).trans ((le_div_iff₀ (pow_pos (by linarith) p)).mpr
        ?_); exact mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ h1.le (by omega)) (pow_nonneg
        (by linarith) p) (zero_le_one.trans (le_max_left _ _)) }
/-- **Theorem 2.7 (`\label{Weaknonc}`, explicit form)**: Sub-golden-ratio growth is non-critical. -/
theorem bddAbove_range_seqA_and_not_tendsto_of_le_mul_pow {x : ℕ → ℤ} (hx : IsTrapSeq x) {ρ C : ℝ}
    (hρ : ρ < φ) (hC : 0 < C) (hx_le : ∀ k ≥ 1, (x k : ℝ) ≤ C * ρ ^ k) : (∃ M : ℝ, ∀ n ≥ 1, ∑ k ∈
    Icc 1 n, tR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)) ≤ M) ∧ BddAbove (Set.range (seqA x)) ∧ ¬
    Tendsto (seqA x) atTop atTop := by
  set ρ₁ := max ρ (3 / 2); set ρ' := (ρ₁ + φ) / 2; have h1 : 1 < ρ₁ := lt_of_lt_of_le
    (by norm_num : (1 : ℝ) < 3 / 2) (le_max_right _ _); have h2 : ρ₁ < φ := max_lt hρ (lt_trans
    (by norm_num : (3 / 2 : ℝ) < 2) φGt2); have hρ'1 : 1 < ρ' := (by dsimp [ρ']; linarith); have
    hρ'2 : ρ' < φ := (by dsimp [ρ']; linarith); have hρ1ρ' : ρ₁ < ρ' := (by dsimp [ρ']; linarith);
    obtain ⟨C', hC', htail⟩ := exists_tailR_le_div_pow hρ'1 hρ'2; set r := ρ₁ / ρ'; have hr0 : 0 ≤ r
    := div_nonneg (by linarith) (by linarith); have hr1 : r < 1 := (div_lt_one (by linarith)).mpr
    hρ1ρ'; have hρp : 0 < ρ := (by
      by_contra! hle; have h := hx_le 1 le_rfl; rw [pow_one] at h; linarith [hx.cast_pos le_rfl,
        mul_nonpos_of_nonneg_of_nonpos hC.le hle]); set M := C' * C * ρ₁ / (1 - r); have hM (n : ℕ)
    (_ : 1 ≤ n) : ∑ k ∈ Icc 1 n, tR x n k * ((x (k + 1) : ℝ) - (x k : ℝ)) ≤ M := (by
      have hgle : ∑ k ∈ Icc 1 n, r ^ k ≤ 1 / (1 - r) := (by
          have hsub : ∑ k ∈ Icc 1 n, r ^ k ≤ ∑ k ∈ Finset.range (n + 1), r ^ k :=
            sum_le_sum_of_subset_of_nonneg (fun k hk ↦ mem_range.mpr
            (by have := (mem_Icc.mp hk).2; omega)) fun k _ _ ↦ pow_nonneg hr0 k; rw [le_div_iff₀
            (sub_pos.mpr hr1)]; linarith [mlmr hsub (sub_pos.mpr hr1).le, mul_geom_sum r n,
            pow_nonneg hr0 (n + 1)]); refine le_trans (b := ∑ k ∈ Icc 1 n, (C' * C * ρ₁) * r ^ k)
        (sum_le_sum fun k hk ↦ ?_) ?_; {
          rw [mem_Icc] at hk; have hd : (x (k + 1) : ℝ) - (x k : ℝ) ≤ C * ρ₁ ^ (k + 1) := (by
              have := mlml (pow_le_pow_left₀ hρp.le (le_max_left ρ (3 / 2)) (k + 1)) hC.le; linarith
                [hx_le (k + 1) (by omega), hx.cast_pos hk.1]); refine (mul_le_mul (htail hx hk.1
            hk.2) hd (sub_nonneg.mpr (by exact_mod_cast (hx.2 k hk.1).le)) (div_nonneg hC'.le
            (pow_nonneg (by linarith) k))).trans (le_of_eq ?_); change (C' / ρ' ^ k) * (C * ρ₁ ^ (k
            + 1)) = (C' * C * ρ₁) * (ρ₁ / ρ') ^ k; rw [div_pow ρ₁ ρ' k, pow_succ ρ₁ k]; ring };
        { dsimp [M]; rw [← mul_sum, ← mul_one_div]; exact mlml hgle (by positivity) }); exact ⟨⟨M,
    hM⟩, bddAbove_range_seqA_of_sum_tailR_le hx hM, not_tendsto_seqA_atTop_of_sum_tailR_le hx hM⟩
/-- **Theorem 2.7 (`\label{Weaknonc}`, `IsBigO` form)**: $x_k = O(\rho^k)$ is non-critical. -/
theorem bddAbove_range_seqA_and_not_tendsto_of_isBigO {x : ℕ → ℤ} (hx : IsTrapSeq x) {ρ : ℝ} (hρ0 :
    0 ≤ ρ) (hρ : ρ < φ) (hO : (fun k : ℕ ↦ (x k : ℝ)) =O[atTop] (fun k : ℕ ↦ ρ ^ k)) : BddAbove
    (Set.range (seqA x)) ∧ ¬ Tendsto (seqA x) atTop atTop := by
  set ρ₁ := max ρ (3 / 2); have h1 : 1 < ρ₁ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3 / 2)
    (le_max_right _ _); have h2 : ρ₁ < φ := max_lt hρ (lt_trans (by norm_num : (3 / 2 : ℝ) < 2)
    φGt2); obtain ⟨c, hc⟩ := hO.bound; obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hc; set C := max 1
    (max c (x (max K₀ 1) : ℝ)); have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _);
    refine (bddAbove_range_seqA_and_not_tendsto_of_le_mul_pow hx h2 hC fun k hk ↦ ?_).2; by_cases
    hkK : K₀ ≤ k; {
      have h := hK₀ k hkK; rw [Real.norm_of_nonneg (hx.cast_pos hk).le, Real.norm_of_nonneg
        (pow_nonneg hρ0 k)] at h; exact h.trans (mul_le_mul ((le_max_left _ _).trans (le_max_right _
        _)) (pow_le_pow_left₀ hρ0 (le_max_left _ _) k) (pow_nonneg hρ0 k) hC.le) }
  · have hle : (x k : ℝ) ≤ (x (max K₀ 1) : ℝ) := by exact_mod_cast hx.le_of_le hk (by omega)
    exact ((hle.trans ((le_max_right _ _).trans (le_max_right _ _))).trans_eq (mul_one
      C).symm).trans (mlml (one_le_pow₀ h1.le) hC.le)
/-- Idealized recurrence sequence $\alpha_k$ (`idealAlpha k`, Section 5.3, lines 1160–1163). -/
def idealAlpha : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
      have : k < k + 1 := Nat.lt_succ_self k; idealAlpha k + ∑ j : Fin (k + 1), idealAlpha j.1
termination_by k => k
local notation "αId" => idealAlpha
@[simp] theorem idealAlpha_zero : αId 0 = 1 := by rw [idealAlpha]
theorem idealAlpha_succ (k : ℕ) : αId (k + 1) = αId k + ∑ j ∈ Finset.range (k + 1), αId j := by
  rw [idealAlpha, Fin.sum_univ_eq_sum_range idealAlpha (k + 1)]
@[simp] theorem idealAlpha_one : αId 1 = 2 := by
  rw [idealAlpha_succ 0, range_one, sum_singleton, idealAlpha_zero]; norm_num
/-- Cumulative sum sequence $\beta_k = \sum_{j=0}^k \alpha_j$ (`idealBeta k`, line 1166). -/
def idealBeta (k : ℕ) : ℝ := ∑ j ∈ Finset.range (k + 1), αId j
local notation "βId" => idealBeta
@[simp] theorem idealBeta_zero : βId 0 = 1 := by simp [idealBeta]
theorem idealAlpha_succ_eq_add_idealBeta (k : ℕ) : αId (k + 1) = αId k + βId k := idealAlpha_succ k
theorem idealBeta_succ (k : ℕ) : βId (k + 1) = βId k + αId (k + 1) := sum_range_succ αId (k + 1)
theorem idealBeta_add_two (k : ℕ) : βId (k + 2) = 3 * βId (k + 1) - βId k := by
  linarith [idealBeta_succ (k + 1), idealAlpha_succ_eq_add_idealBeta (k + 1), idealBeta_succ k]
theorem idealAlpha_add_two (k : ℕ) : αId (k + 2) = 3 * αId (k + 1) - αId k := by
  linarith [idealAlpha_succ_eq_add_idealBeta (k + 1), idealBeta_succ k,
    idealAlpha_succ_eq_add_idealBeta k]
theorem one_le_idealAlpha (k : ℕ) : 1 ≤ αId k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [idealAlpha_succ]; have : 0 ≤ ∑ j ∈ Finset.range (k + 1), αId j := sum_nonneg fun j hj ↦
        le_trans zero_le_one (ih j (mem_range.mp hj)); linarith [ih k (Nat.lt_succ_self k)]
theorem idealAlpha_pos (k : ℕ) : 0 < αId k := lt_of_lt_of_le zero_lt_one (one_le_idealAlpha k)
theorem idealAlpha_succ_le_goldenRatioSq_mul (k : ℕ) : αId (k + 1) ≤ φ * αId k := by
  induction k with
  | zero => rw [idealAlpha_one, idealAlpha_zero, mul_one]; exact φGt2.le
  | succ k ih =>
    refine le_of_mul_le_mul_left ?_ φPos; rw [idealAlpha_add_two]; nlinarith
      [goldenRatioSq_sq_sub_three_mul_add_one, idealAlpha_pos (k + 1)]
theorem idealAlpha_le_goldenRatioSq_pow : ∀ k : ℕ, αId k ≤ φ ^ k
  | 0 => (by simp)
  | k + 1 => by
    rw [pow_succ']; exact le_trans (idealAlpha_succ_le_goldenRatioSq_mul k) (mlml
      (idealAlpha_le_goldenRatioSq_pow k) φPos.le)
private lemma unit_step_eq {x : ℕ → ℤ} {a b : ℕ} (hrun : ∀ k, a + 1 ≤ k → k < b → x (k + 1) = x k +
    1) {k j : ℕ} (hak : a + 1 ≤ k) (hkj : k ≤ j) (hjb : j ≤ b) : x j = x k + ((j : ℤ) - (k : ℤ)) :=
    by
  induction j, hkj using Nat.le_induction with
  | base => ring
  | succ j hkj ih => rw [hrun j (le_trans hak hkj) (by omega), ih (by omega)]; push_cast; ring
private lemma sum_diff_eq (R : ℕ → ℝ) {k b : ℕ} (hkb : k ≤ b) : ∑ j ∈ Icc (k + 1) b, ((j : ℝ) - k) *
    (R (j - 1) - R j) = (∑ m ∈ Ico k b, R m) - (b - k) * R b := by
  induction b, hkb using Nat.le_induction with
  | base => rw [Icc_eq_empty (by omega), sum_empty, Ico_self]; simp
  | succ b hkb ih =>
    have hI2 : Ico k (b + 1) = insert b (Ico k b) :=
      (by ext j; simp only [mem_Ico, mem_insert]; omega); rw [icc_succ_top (by omega), sum_insert
      (by simp), hI2, sum_insert (by simp), ih]; simp only [Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one]; ring
section UnitStep
variable {x : ℕ → ℤ} (hx : IsTrapSeq x) {a b n k : ℕ} (ha : 1 ≤ a) (hbn : b < n) (hrun : ∀ r, a + 1
    ≤ r → r < b → x (r + 1) = x r + 1)
include hx ha hbn hrun
theorem tailR_sub_le_sum_Ico_add_of_unit_step (hak : a + 1 ≤ k) (hkb : k ≤ b) : tR x n (k - 1) - tR
    x n k ≤ (∑ m ∈ Ico k b, tR x n m) + (x b : ℝ) * tR x n b := by
  have hk1 : 1 ≤ k := (by omega); rw [tailR_sub_succ x hk1 (by omega), baryMu_eq_sum hx hk1
    (by omega), mul_sum]; have hun : Icc (k + 1) n = Icc (k + 1) b ∪ Icc (b + 1) n :=
    (by ext j; simp only [mem_Icc, mem_union]; omega); rw [hun, sum_union (disjoint_left.mpr fun j
    h1 h2 ↦ by rw [mem_Icc] at h1 h2; omega)]; refine add_le_add ?_ ?_
  · have hle1 : ∑ j ∈ Icc (k + 1) b, (x k : ℝ) * (μB x n j * (1 - (x k : ℝ) / (x j : ℝ))) ≤ ∑ j ∈
      Icc (k + 1) b, ((j : ℝ) - (k : ℝ)) * (tR x n (j - 1) - tR x n j) := by
      refine sum_le_sum fun j hj ↦ ?_; rw [mem_Icc] at hj; have hxj : 0 < (x j : ℝ) := hx.cast_pos
        (by omega); have heq : (x j : ℝ) - (x k : ℝ) = (j : ℝ) - (k : ℝ) :=
        (by exact_mod_cast sub_eq_iff_eq_add'.mpr (unit_step_eq hrun hak (by omega) hj.2)); have hf
        : (x k : ℝ) * (1 - (x k : ℝ) / (x j : ℝ)) ≤ (j : ℝ) - (k : ℝ) := (by
          rw [one_sub_div hxj.ne', heq, ← mul_div_assoc, mul_comm (x k : ℝ), mul_div_assoc]; exact
            mul_le_of_le_one_right (sub_nonneg.mpr (by exact_mod_cast (by omega : k ≤ j)))
            ((div_le_one hxj).mpr (by exact_mod_cast hx.le_of_le hk1 (by omega)))); rw [show (x k :
        ℝ) * (baryMu x n j * (1 - (x k : ℝ) / (x j : ℝ))) = ((x k : ℝ) * (1 - (x k : ℝ) / (x j :
        ℝ))) * μB x n j by ring, tailR_sub_succ x (by omega) (by omega)]; exact mlmr hf
        (hx.baryMu_nonneg n j)
    rw [sum_diff_eq (tR x n) hkb] at hle1; linarith [mul_nonneg (sub_nonneg.mpr
      (by exact_mod_cast hkb : (k : ℝ) ≤ b)) (hx.tailR_nonneg n b)]
  { rw [tailR_def, mul_sum]; refine sum_le_sum fun j hj ↦ ?_; rw [mem_Icc] at hj; have hd : 0 ≤ (x k
      : ℝ) / (x j : ℝ) := div_nonneg (hx.cast_pos hk1).le (hx.cast_pos (by omega)).le; exact (mlml
      (mul_le_of_le_one_right (hx.baryMu_nonneg n j) (by linarith)) (hx.cast_pos hk1).le).trans
      (mlmr (by exact_mod_cast hx.le_of_le hk1 hkb) (hx.baryMu_nonneg n j)) }
theorem tailR_sub_le_idealAlpha_mul (hab : a < b) {m : ℕ} (hm : m ≤ b - a) : tR x n (b - m) ≤ αId m
    * (x b : ℝ) * tR x n b := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero =>
      simp only [Nat.sub_zero, idealAlpha_zero, one_mul]; exact le_mul_of_one_le_left
        (hx.tailR_nonneg n b) (hx.one_le_cast (by omega))
    | succ m =>
      have hstep := tailR_sub_le_sum_Ico_add_of_unit_step hx ha hbn hrun (by omega : a + 1 ≤ b - m)
        (Nat.sub_le b m); rw [show b - m - 1 = b - (m + 1) by omega] at hstep; have hbij : ∑ r ∈ Ico
        (b - m) b, tR x n r = ∑ j ∈ Finset.range m, tR x n (b - (j + 1)) := sum_bij (fun (r : ℕ) _ ↦
        b - 1 - r) (fun r hr ↦ by rw [mem_Ico] at hr; exact mem_range.mpr (by omega)) (fun r₁ hr₁ r₂
        hr₂ h ↦ by rw [mem_Ico] at hr₁ hr₂; omega) (fun j hj ↦
        by rw [mem_range] at hj; exact ⟨b - (j + 1), mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun r hr ↦ by rw [mem_Ico] at hr; congr 2; omega); have hsum_le : (∑ r ∈ Ico (b - m) b, tR
        x n r) + (x b : ℝ) * tR x n b ≤ (∑ j ∈ Finset.range (m + 1), αId j) * (x b : ℝ) * tR x n b
        := (by
          rw [hbij, sum_range_succ' idealAlpha m, add_mul, add_mul, idealAlpha_zero, one_mul,
            sum_mul, sum_mul]; refine add_le_add (sum_le_sum fun j hj ↦ ?_) le_rfl; rw [mem_range]
            at hj; exact ih (j + 1) (by omega) (by omega)); rw [idealAlpha_succ, add_mul, add_mul];
        linarith [ih m (Nat.lt_succ_self m) (by omega)]
theorem div_idealAlpha_mul_le_tailR (hab : a < b) : (∏ r ∈ Icc 1 a, (1 / (1 + (x r : ℝ)))) / (αId (b
    - a) * (x b : ℝ)) ≤ tR x n b := by
  rw [div_le_iff₀ (mul_pos (idealAlpha_pos _) (hx.cast_pos (by omega)))]; have h1 :=
    prod_inv_one_add_le_tailR hx (by omega : a < n); have h2 := tailR_sub_le_idealAlpha_mul hx ha
    hbn hrun hab le_rfl; rw [show b - (b - a) = a by omega] at h2; linarith
end UnitStep
theorem tailR_mul_cast_succ_le_baryU {x : ℕ → ℤ} (hx : IsTrapSeq x) (b n : ℕ) : tR x n b *
    (x (b + 1) : ℝ) ≤ baryU x n := by
  rw [baryU_def, tailR_def, sum_mul]; refine le_trans (sum_le_sum fun k hk ↦ ?_)
    (sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by rw [mem_Icc] at hk ⊢; omega) fun k hk _ ↦
    mul_nonneg (hx.baryMu_nonneg n k) (hx.cast_pos (mem_Icc.mp hk).1).le); rw [mem_Icc] at hk; exact
    mlml (by exact_mod_cast hx.le_of_le (by omega) hk.1) (hx.baryMu_nonneg n k)
/-- Piecewise unit-step trap sequence associated with $y$ and $B$ (Section 5.3, line 1138). -/
noncomputable def stageSeq (y : ℕ → ℤ) (B : ℕ → ℕ) (k : ℕ) : ℤ := if k ≤ B 0 then (k : ℤ)
  else let m := Nat.findGreatest (fun j ↦ B j + 1 ≤ k) k; y (B m) + ((k : ℤ) - ((B m : ℤ) + 1))
private lemma step_ge {B : ℕ → ℕ} (hB0 : 2 ≤ B 0) (hB : ∀ m, B m + 2 ≤ B (m + 1)) : ∀ m : ℕ, m + 2 ≤
    B m
  | 0 => hB0
  | m + 1 => (by have := step_ge hB0 hB m; have := hB m; omega)
private lemma step_mono {B : ℕ → ℕ} (hB : ∀ m, B m + 2 ≤ B (m + 1)) : StrictMono B :=
    strictMono_nat_of_lt_succ fun m ↦ by have := hB m; omega
local notation "stSeq" => stageSeq
theorem stageSeq_of_le (y : ℕ → ℤ) (B : ℕ → ℕ) {k : ℕ} (hk : k ≤ B 0) : stSeq y B k = (k : ℤ) :=
    by rw [stageSeq, ite_eq_left hk]
section StageSeq
variable {y : ℕ → ℤ} (hy1 : 1 ≤ y 1) (hy : ∀ k ≥ 1, y k < y (k + 1)) {B : ℕ → ℕ} (hB0 : 2 ≤ B 0)
    (hB0_y : (B 0 : ℤ) < y (B 0)) (hB : ∀ m, B m + 2 ≤ B (m + 1))
theorem stageSeq_of_mem_Icc (y : ℕ → ℤ) {B : ℕ → ℕ} (hB0 : 2 ≤ B 0) (hB : ∀ m, B m + 2 ≤ B (m + 1))
    {m k : ℕ} (h1 : B m + 1 ≤ k) (h2 : k ≤ B (m + 1)) : stSeq y B k = y (B m) + ((k : ℤ) - ((B m :
    ℤ) + 1)) := by
  have hmono := (step_mono hB).monotone; have hB0_le : B 0 ≤ B m := hmono (Nat.zero_le m); have
    hm_le : m + 2 ≤ B m := step_ge hB0 hB m; rw [stageSeq, ite_eq_right (by omega)]; have hfg :
    Nat.findGreatest (fun j ↦ B j + 1 ≤ k) k = m := (by
      rw [Nat.findGreatest_eq_iff]; refine ⟨by omega, fun _ ↦ h1, fun n hmn _ ↦ ?_⟩; have : B (m +
        1) ≤ B n := hmono hmn; omega); dsimp; rw [hfg]
private lemma mem_stage_cases {B : ℕ → ℕ} (hB0 : 2 ≤ B 0) (hB : ∀ m, B m + 2 ≤ B (m + 1)) (k : ℕ) :
    k ≤ B 0 ∨ ∃ m : ℕ, B m + 1 ≤ k ∧ k ≤ B (m + 1) := by
  by_cases hk : k ≤ B 0; { exact Or.inl hk }; {
      right; let m := Nat.findGreatest (fun j ↦ B j + 1 ≤ k) k; have hm1 : B m + 1 ≤ k :=
        Nat.findGreatest_spec (P := fun j ↦ B j + 1 ≤ k) (Nat.zero_le k) (by omega : B 0 + 1 ≤ k);
        have hm_le : m + 2 ≤ B m := step_ge hB0 hB m; have hm2 : ¬ (B (m + 1) + 1 ≤ k) := fun h ↦
        not_le.mpr (lt_add_one m) (Nat.le_findGreatest (P := fun j ↦ B j + 1 ≤ k)
        (by omega : m + 1 ≤ k) h); exact ⟨m, hm1, by omega⟩ }
private lemma y_add_sub_le {y : ℕ → ℤ} (hy : ∀ k ≥ 1, y k < y (k + 1)) {j k : ℕ} (hj : 1 ≤ j) (hjk :
    j ≤ k) : y j + ((k : ℤ) - (j : ℤ)) ≤ y k := by
  induction k, hjk using Nat.le_induction with
  | base => simp
  | succ k hjk ih => have := hy k (le_trans hj hjk); push_cast; omega
private lemma y_self_le {y : ℕ → ℤ} (hy1 : 1 ≤ y 1) (hy : ∀ k ≥ 1, y k < y (k + 1)) {k : ℕ} (hk : 1
    ≤ k) : (k : ℤ) ≤ y k := by
  have h := y_add_sub_le hy (by decide : 1 ≤ 1) hk; push_cast at h; omega
private lemma y_one_le {y : ℕ → ℤ} (hy1 : 1 ≤ y 1) (hy : ∀ k ≥ 1, y k < y (k + 1)) {k : ℕ} (hk : 1 ≤
    k) : (1 : ℝ) ≤ (y k : ℝ) := by
  exact_mod_cast le_trans (by exact_mod_cast hk : (1 : ℤ) ≤ (k : ℤ)) (y_self_le hy1 hy hk)
include hy1 hy hB0 hB0_y hB
theorem isTrapSeq_stageSeq_and_le : IsTrapSeq (stSeq y B) ∧ ∀ k ≥ 1, stSeq y B k ≤ y k := by
  have hle : ∀ k ≥ 1, stSeq y B k ≤ y k := fun k hk ↦ (by
      rcases mem_stage_cases hB0 hB k with hk0 | ⟨m, hm1, hm2⟩;
        { rw [stageSeq_of_le y B hk0]; exact y_self_le hy1 hy hk }; {
          rw [stageSeq_of_mem_Icc y hB0 hB hm1 hm2]; have h1 := hy (B m)
            (by have := step_ge hB0 hB m; omega); have h2 := y_add_sub_le hy
            (by omega : 1 ≤ B m + 1) hm1; push_cast at h2; omega }); refine
        ⟨⟨by rw [stageSeq_of_le y B (by omega : 1 ≤ B 0)]; decide, fun k hk ↦ ?_⟩, hle⟩; rcases
        mem_stage_cases hB0 hB k with hk0 | ⟨m, hm1, hm2⟩; {
          rcases eq_or_lt_of_le hk0 with rfl | hlt; {
              rw [stageSeq_of_le y B le_rfl, stageSeq_of_mem_Icc y hB0 hB (m := 0) le_rfl
                (by have := hB 0; omega)]; omega };
            { rw [stageSeq_of_le y B hk0, stageSeq_of_le y B (by omega)]; push_cast; omega } }; {
          rcases eq_or_lt_of_le hm2 with rfl | hlt; {
              have h1 := stageSeq_of_mem_Icc y hB0 hB hm1 le_rfl; have h2 := stageSeq_of_mem_Icc y
                hB0 hB (m := m + 1) le_rfl (by have := hB (m + 1); omega); have h3 := hy (B m)
                (by have := step_ge hB0 hB m; omega); have h4 := y_add_sub_le hy
                (by omega : 1 ≤ B m + 1) hm1; push_cast at h1 h2 h4; rw [h1, h2]; omega }; {
              rw [stageSeq_of_mem_Icc y hB0 hB hm1 hm2, stageSeq_of_mem_Icc y hB0 hB (m := m)
                (by omega) (by omega)]; push_cast; omega } }
theorem stageSeq_baryU_ge (m : ℕ) : ((∏ r ∈ Icc 1 (B m + 1), (1 / (1 + (y r : ℝ)))) / ((y (B m) : ℝ)
    + 1)) * ((y (B (m + 1)) : ℝ) / ((B (m + 1) : ℝ) * φ ^ B (m + 1))) ≤ baryU (stSeq y B) (B (m + 1)
    + 1) := by
  obtain ⟨hx, hle⟩ := isTrapSeq_stageSeq_and_le hy1 hy hB0 hB0_y hB; set a := B m + 1; set b := B (m
    + 1); have hab : a < b := (by have := hB m; omega); have hrun : ∀ r, a + 1 ≤ r → r < b → stSeq y
    B (r + 1) = stSeq y B r + 1 := fun r _ _ ↦ (by
      rw [stageSeq_of_mem_Icc y hB0 hB (m := m) (by omega) (by omega), stageSeq_of_mem_Icc y hB0 hB
        (m := m) (by omega) (by omega)]; push_cast; ring); have hU := tailR_mul_cast_succ_le_baryU
    hx b (b + 1); have hR := div_idealAlpha_mul_le_tailR hx (by omega : 1 ≤ a)
    (Nat.lt_succ_self b) hrun hab; have hxb1 : stSeq y B (b + 1) = y b := (by
      have h := stageSeq_of_mem_Icc y hB0 hB (m := m + 1) le_rfl (by have := hB (m + 1); omega);
        push_cast at h; simpa [b] using h); rw [hxb1] at hU; have hxb : (stSeq y B b : ℝ) ≤ ((y (B
    m) : ℝ) + 1) * (b : ℝ) := (by
      have h1 : (stSeq y B b : ℝ) = (y (B m) : ℝ) + ((b : ℝ) - ((B m : ℝ) + 1)) := (by
          have h0 := stageSeq_of_mem_Icc y hB0 hB (m := m) (k := b) hab.le le_rfl; exact_mod_cast
            h0); have hyB : (1 : ℝ) ≤ y (B m) := y_one_le hy1 hy
        (by have := step_ge hB0 hB m; omega); have hb1 : (1 : ℝ) ≤ b :=
        (by exact_mod_cast (by omega : 1 ≤ b)); nlinarith [Nat.cast_nonneg (α := ℝ) (B m)]); have hα
    : αId (b - a) ≤ φ ^ b := (idealAlpha_le_goldenRatioSq_pow (b - a)).trans (pow_le_pow_right₀
    φGt1.le (Nat.sub_le b a)); set P := ∏ r ∈ Icc 1 a, (1 / (1 + (y r : ℝ))); have hP : 0 < P :=
    prod_pos fun r hr ↦ (by have := y_one_le hy1 hy (mem_Icc.mp hr).1; positivity); have hPQ : P ≤ ∏
    r ∈ Icc 1 a, (1 / (1 + (stSeq y B r : ℝ))) := prod_le_prod₀ (fun r hr ↦
    by have := y_one_le hy1 hy (mem_Icc.mp hr).1; positivity) fun r hr ↦ one_div_le_one_div_of_le
    (by linarith [hx.cast_pos (mem_Icc.mp hr).1])
    (by have : (stSeq y B r : ℝ) ≤ y r := (by exact_mod_cast hle r (mem_Icc.mp hr).1); linarith);
    have hd : 0 < αId (b - a) * (stSeq y B b : ℝ) := mul_pos (idealAlpha_pos _) (hx.cast_pos
    (by omega)); have hRl : P / (φ ^ b * (((y (B m) : ℝ) + 1) * b)) ≤ tR (stSeq y B) (b + 1) b :=
    ((div_le_div_of_nonneg_left hP.le hd (mul_le_mul hα hxb (hx.cast_pos (by omega)).le (pow_nonneg
    φPos.le b))).trans (div_le_div_of_nonneg_right hPQ hd.le)).trans hR; refine le_trans ?_ hU; rw
    [show (P / ((y (B m) : ℝ) + 1)) * ((y b : ℝ) / ((b : ℝ) * φ ^ b)) = (P / (φ ^ b * (((y (B m) :
    ℝ) + 1) * b))) * y b by rw [div_mul_div_comm, mul_div_right_comm]; congr 2; ring]; exact mlmr
    hRl (zero_le_one.trans (y_one_le hy1 hy (by omega)))
end StageSeq
/-- **Theorem 2.8 (`\label{Weaknonctwo}`, ratio form)**: unbounded $U_n, a_n$ below $y$. -/
theorem exists_isTrapSeq_le_and_not_bddAbove_of_tendsto {y : ℕ → ℤ} (hy1 : 1 ≤ y 1) (hy : ∀ k ≥ 1, y
    k < y (k + 1)) (htend : Tendsto (fun k : ℕ ↦ (y k : ℝ) / ((k : ℝ) * φ ^ k)) atTop atTop) : ∃ x :
    ℕ → ℤ, IsTrapSeq x ∧ (∀ k ≥ 1, x k ≤ y k) ∧ (∀ M : ℝ, ∃ n ≥ 1, M ≤ baryU x n) ∧ (∀ M : ℝ, ∃ n ≥
    1, M ≤ seqA x n) ∧ ¬ BddAbove (Set.range (baryU x)) ∧ ¬ BddAbove (Set.range (seqA x)) := by
  have hg (C : ℝ) := eventually_atTop.mp (tendsto_atTop.mp htend C); set b0 := max (hg 1).choose 2;
    have hb0g : 2 ≤ b0 := le_max_right _ _; have hb0y : (b0 : ℤ) < y b0 := (by
      have hdp : 0 < (b0 : ℝ) * φ ^ b0 := mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos φPos _);
        have := (le_div_iff₀ hdp).mp ((hg 1).choose_spec b0 (le_max_left _ _)); have : 1 < φ ^ b0 :=
        one_lt_pow₀ φGt1 (by omega); exact_mod_cast (by nlinarith : (b0 : ℝ) < y b0)); let wt (b :
    ℕ) : ℝ := (∏ r ∈ Icc 1 (b + 1), (1 / (1 + (y r : ℝ)))) / ((y b : ℝ) + 1); let B : ℕ → ℕ := fun n
    ↦ Nat.rec (motive := fun _ ↦ ℕ) b0 (fun m bm ↦ max (hg (((m : ℝ) + 1) / wt bm)).choose (bm + 2))
    n; have hBs (m : ℕ) : B m + 2 ≤ B (m + 1) := le_max_right _ _; have hBv (m : ℕ) : (m : ℝ) + 1 ≤
    wt (B m) * ((y (B (m + 1)) : ℝ) / ((B (m + 1) : ℝ) * φ ^ B (m + 1))) := (by
      have h1 : 1 ≤ B m := (by have := step_ge hb0g hBs m; omega); have hwp : 0 < wt (B m) :=
        div_pos (prod_pos fun r hr ↦ by have := y_one_le hy1 hy (mem_Icc.mp hr).1; positivity)
        (by linarith [y_one_le hy1 hy h1]); exact (div_le_iff₀' hwp).mp ((hg (((m : ℝ) + 1) / wt (B
        m))).choose_spec _ (le_max_left _ _))); obtain ⟨hx, hle⟩ := isTrapSeq_stageSeq_and_le hy1 hy
    hb0g hb0y hBs; have hU (M : ℝ) : ∃ n ≥ 1, M ≤ baryU (stSeq y B) n := (by
      obtain ⟨m, hm⟩ := exists_nat_gt M; exact ⟨B (m + 1) + 1, by
          omega, (by linarith : M ≤ (m : ℝ) + 1).trans ((hBv m).trans (stageSeq_baryU_ge hy1 hy hb0g
            hb0y hBs m))⟩); have hA (M : ℝ) : ∃ n ≥ 1, M ≤ seqA (stSeq y B) n := (by
          obtain ⟨n, hn1, hnM⟩ := hU M; exact ⟨n, hn1,
            by rw [seqA_eq_baryEps_add_baryU hx hn1]; linarith [baryEps_nonneg hx hn1]⟩); exact
        ⟨stSeq y B, hx, hle, hU, hA, fun ⟨M, hM⟩ ↦ by
          obtain ⟨n, _, hn⟩ := hU (M + 1); linarith [hM ⟨n, rfl⟩], fun ⟨M, hM⟩ ↦
            by obtain ⟨n, _, hn⟩ := hA (M + 1); linarith [hM ⟨n, rfl⟩]⟩
/-- **Theorem 2.8 (`\label{Weaknonctwo}`, `IsLittleO` form)**: $k \phi^k = o(y_k)$. -/
theorem exists_isTrapSeq_le_and_not_bddAbove_of_isLittleO {y : ℕ → ℤ} (hy1 : 1 ≤ y 1) (hy : ∀ k ≥ 1,
    y k < y (k + 1)) (ho : (fun k : ℕ ↦ (k : ℝ) * φ ^ k) =o[atTop] (fun k : ℕ ↦ (y k : ℝ))) : ∃ x :
    ℕ → ℤ, IsTrapSeq x ∧ (∀ k ≥ 1, x k ≤ y k) ∧ (∀ M : ℝ, ∃ n ≥ 1, M ≤ baryU x n) ∧ (∀ M : ℝ, ∃ n ≥
    1, M ≤ seqA x n) ∧ ¬ BddAbove (Set.range (baryU x)) ∧ ¬ BddAbove (Set.range (seqA x)) := by
  refine exists_isTrapSeq_le_and_not_bddAbove_of_tendsto hy1 hy (tendsto_atTop.mpr fun M ↦ ?_); set
    m := max M 1; have hm : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_right M 1); obtain ⟨N, hN⟩
    := eventually_atTop.mp (ho.def (one_div_pos.mpr hm)); refine eventually_atTop.mpr ⟨max N 1, fun
    k hk ↦ ?_⟩; have hk1 : 1 ≤ k := le_of_max_le_right hk; have hd : 0 < (k : ℝ) * φ ^ k := mul_pos
    (Nat.cast_pos.mpr hk1) (pow_pos φPos k); have h2 := hN k (le_of_max_le_left hk); rw
    [Real.norm_of_nonneg hd.le, Real.norm_of_nonneg (zero_le_one.trans (y_one_le hy1 hy hk1))]
    at h2; refine (le_max_left M 1).trans ((le_div_iff₀ hd).mpr ?_); have := mlml h2 hm.le; rw [←
    mul_assoc m (1 / m), mul_one_div_cancel hm.ne', one_mul] at this; linarith
/-- **Remark 2.9 (`\label{remark:counterexample}`, l. 304–308)**: $\rho > \phi$ counterexample. -/
theorem exists_isTrapSeq_le_pow_and_not_bddAbove {ρ : ℝ} (hρ : φ < ρ) : ∃ x : ℕ → ℤ, IsTrapSeq x ∧
    (∀ k ≥ 1, x k ≤ ⌊ρ ^ k⌋) ∧ (∀ k ≥ 1, (x k : ℝ) ≤ ρ ^ k) ∧ ¬ BddAbove (Set.range (baryU x)) ∧ ¬
    BddAbove (Set.range (seqA x)) := by
  have h2 : 2 < ρ := lt_trans φGt2 hρ; let y : ℕ → ℤ := fun k ↦ ⌊ρ ^ k⌋; have hy1 : 1 ≤ y 1 :=
    (by dsimp [y]; rw [pow_one, Int.le_floor]; norm_cast; linarith); have hy : ∀ k ≥ 1, y k < y (k +
    1) := fun k hk ↦ (by
      have hp : 2 ≤ ρ ^ k := le_trans (by rw [pow_one]; exact h2.le) (pow_le_pow_right₀
        (by linarith) hk); have hfl : ⌊ρ ^ k⌋ + 1 ≤ ⌊ρ ^ (k + 1)⌋ :=
        (by rw [← Int.floor_add_one]; exact Int.floor_mono (by rw [pow_succ]; nlinarith)); dsimp
        [y]; omega); set r := ρ / φ; have hr : 1 < r := (one_lt_div φPos).mpr hρ; set δ := r - 1;
    have hδ : 0 < δ := sub_pos.mpr hr; have htend : Tendsto (fun k : ℕ ↦ (y k : ℝ) / ((k : ℝ) * φ ^
    k)) atTop atTop := (by
      refine tendsto_atTop.mpr fun M ↦ eventually_atTop.mpr ?_; obtain ⟨N, hN⟩ := exists_nat_gt (18
        * max M 0 / δ ^ 2 + 2); refine ⟨max N 2, fun k hk ↦ ?_⟩; have hk2 : 2 ≤ k :=
        le_of_max_le_right hk; have hkg : 18 * max M 0 / δ ^ 2 + 2 < k := lt_of_lt_of_le hN
        (by exact_mod_cast le_of_max_le_left hk); have hp2 : 2 ≤ ρ ^ k := le_trans
        (by rw [pow_one]; exact h2.le) (pow_le_pow_right₀ (by linarith) (by omega)); have hyk : ρ ^
        k / 2 ≤ y k := (by dsimp [y]; linarith [Int.sub_one_lt_floor (ρ ^ k)]); have hd : 0 < (k :
        ℝ) * φ ^ k := mul_pos (Nat.cast_pos.mpr (by omega)) (pow_pos φPos k); have hrat : r ^ k / (2
        * k) ≤ (y k : ℝ) / ((k : ℝ) * φ ^ k) := (le_of_eq
        (by dsimp [r]; rw [div_pow]; have := pow_ne_zero k φPos.ne'; field_simp)).trans
        (div_le_div_of_nonneg_right hyk hd.le); have hhalf : (k : ℝ) / 3 * δ ≤ r ^ (k / 2) := (by
          have : (k : ℝ) ≤ 3 * ((k / 2 : ℕ) : ℝ) :=
            (by exact_mod_cast (by omega : k ≤ 3 * (k / 2))); have h1 := bernoulli_le hr.le (k / 2);
            dsimp [δ]; nlinarith); have hsq : ((k : ℝ) / 3 * δ) ^ 2 ≤ r ^ k := (pow_le_pow_left₀
        (by positivity) hhalf 2).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ hr.le (Nat.div_mul_le_self k 2)); have hq : (k :
        ℝ) * δ ^ 2 / 18 ≤ r ^ k / (2 * k) := (by
          have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega); rw [div_le_div_iff₀ (by norm_num)
            (by positivity)]; nlinarith); have hM : M ≤ (k : ℝ) * δ ^ 2 / 18 := (by
          have := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp (by linarith : 18 * max M 0 / δ ^ 2 < k);
            linarith [le_max_left M 0]); exact hM.trans (hq.trans hrat)); obtain ⟨x, hx, hle, _, _,
    hU, hA⟩ := exists_isTrapSeq_le_and_not_bddAbove_of_tendsto hy1 hy htend; exact ⟨x, hx, hle, fun
    k hk ↦ (by exact_mod_cast hle k hk : (x k : ℝ) ≤ _).trans (Int.floor_le _), hU, hA⟩
end Papers.arxiv_2509_03697
