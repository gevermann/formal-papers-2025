module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Castorrini and Théophile Dolmaire,
   "Four collapsing one-dimensional particles: a dynamical system approach of the spherical
   billiard reduction", arXiv:2512.24812 (v2), https://arxiv.org/abs/2512.24812. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2512_24812.PiecewiseLinear

import Mathlib.Analysis.Complex.Basic
/-! # Spectral Study of Branch Matrices $P_1, P_2, P_3$ and Branch-Cone Dynamics
Characteristic polynomials (`charpoly_bToBMatrix1`, `charpoly_bToBMatrix2`, `charpoly_bToBMatrix3`),
eigenvalues, eigenspaces, invariant planes, $2 \times 2$ similarity normal forms, $J$-transfer
$P_3 = J P_1 J$, and Section 5.2 branch-cone dynamics for Castorrini and Dolmaire,
`arXiv:2512.24812v2` (Sections 5.1–5.2, Propositions 5.1 and 5.3; under standard Lean axioms). -/
@[expose] public section
open Filter Polynomial Real Module.End
open scoped Matrix RealInnerProductSpace Topology
namespace Papers.arxiv_2512_24812
noncomputable section
local notation "α" => restitutionAlpha
local notation "P₁" => bToBMatrix1
local notation "P₂" => bToBMatrix2
local notation "P₃" => bToBMatrix3
/-! ### Linear action, invariant planes, and shared helpers -/
/-- Linear endomorphism of `Vec3` induced by `matAct M`. -/
def matActLin (M : Matrix (Fin 3) (Fin 3) ℝ) : Module.End ℝ Vec3 where
  toFun := matAct M; map_add' := matAct_add M; map_smul' := matAct_smul M
theorem matActLin_def (M : Matrix (Fin 3) (Fin 3) ℝ) (u : Vec3) : matActLin M u = matAct M u := rfl
@[simp, grind =] theorem matActLin_apply (M : Matrix (Fin 3) (Fin 3) ℝ) (u : Vec3) :
    matActLin M u = matAct M u := rfl
/-- Coordinate hyperplane $\{u \in \mathbb{R}^3 \mid u_2 = 0\}$, invariant under $P_1$. -/
def planeZZero : Submodule ℝ Vec3 where
  carrier := { u | u 2 = 0 }; zero_mem' := rfl
  add_mem' {u v} hu hv := by change u 2 + v 2 = 0; rw [Set.mem_ofPred_eq] at hu hv; linarith
  smul_mem' c {u} hu := by change c * u 2 = 0; rw [Set.mem_ofPred_eq] at hu; simp [hu]
@[simp, grind =] theorem mem_planeZZero_iff (u : Vec3) : u ∈ planeZZero ↔ u 2 = 0 := Iff.rfl
/-- Diagonal hyperplane $\{u \in \mathbb{R}^3 \mid u_0 = u_2\}$, invariant under $P_2$. -/
def planeXEqZ : Submodule ℝ Vec3 where
  carrier := { u | u 0 = u 2 }; zero_mem' := rfl
  add_mem' {u v} hu hv := by change u 0 + v 0 = u 2 + v 2; rw [Set.mem_ofPred_eq] at hu hv; linarith
  smul_mem' c {u} hu := by change c * u 0 = c * u 2; rw [Set.mem_ofPred_eq] at hu; rw [hu]
@[simp, grind =] theorem mem_planeXEqZ_iff (u : Vec3) : u ∈ planeXEqZ ↔ u 0 = u 2 := Iff.rfl
private lemma coord_cont (i : Fin 3) : Continuous (fun u : Vec3 ↦ u i) :=
  (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
private lemma a4 (r : ℝ) : α r ^ 2 - 4 * r = (r ^ 2 - 14 * r + 1) / 4 := by
  rw [restitutionAlpha_def]; ring
private lemma a2 (r : ℝ) : α r ^ 2 - 2 * r = (r ^ 2 - 6 * r + 1) / 4 := by
  rw [restitutionAlpha_def]; ring
private lemma sq4 (r : ℝ) : sqrt (α r ^ 2 - 4 * r) = sqrt (r ^ 2 - 14 * r + 1) / 2 := by
  rw [a4, sqrt_div' _ (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
private lemma q14 (r : ℝ) : r ^ 2 - 14 * r + 1 = (r - (7 - 4 * sqrt 3)) * (r - (7 + 4 * sqrt 3)) :=
  by have := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); nlinarith
private lemma q6 (r : ℝ) : r ^ 2 - 6 * r + 1 = (r - (3 - 2 * sqrt 2)) * (r - (3 + 2 * sqrt 2)) := by
  have := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); nlinarith
private lemma r1b : 0 < 7 - 4 * sqrt 3 ∧ 7 - 4 * sqrt 3 < 1 := by
  have := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3); constructor <;> nlinarith [sqrt_nonneg 3]
private lemma r2b : 0 < 3 - 2 * sqrt 2 ∧ 3 - 2 * sqrt 2 < 1 := by
  have := sq_sqrt (by norm_num : (0 : ℝ) ≤ 2); constructor <;> nlinarith [sqrt_nonneg 2]
private lemma q14_nn {r : ℝ} (h : r ∈ Set.Ioc 0 (7 - 4 * sqrt 3)) : 0 ≤ r ^ 2 - 14 * r + 1 :=
  q14 r ▸ mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h.2) (by nlinarith [h.2, r1b.2])
private lemma q14_pos {r : ℝ} (h : r ∈ Set.Ioo 0 (7 - 4 * sqrt 3)) : 0 < r ^ 2 - 14 * r + 1 :=
  q14 r ▸ mul_pos_of_neg_of_neg (sub_neg.mpr h.2) (by nlinarith [h.2, r1b.2])
private lemma q14_neg {r : ℝ} (h : r ∈ Set.Ioc (7 - 4 * sqrt 3) 1) : r ^ 2 - 14 * r + 1 < 0 :=
  q14 r ▸ mul_neg_of_pos_of_neg (sub_pos.mpr h.1) (by nlinarith [h.2, sqrt_nonneg 3])
private lemma q6_pos {r : ℝ} (h : r ∈ Set.Ioo 0 (3 - 2 * sqrt 2)) : 0 < α r ^ 2 - 2 * r := by
  rw [a2, q6]; linarith [mul_pos_of_neg_of_neg (sub_neg.mpr h.2)
    (by nlinarith [h.2, r2b.2, sqrt_nonneg 2] : r - (3 + 2 * sqrt 2) < 0)]
private lemma q_le_iff {r r₁ r₂ c : ℝ} (hc : 0 < c) (hr2 : r < r₂) :
    0 ≤ c * ((r - r₁) * (r - r₂)) ↔ r ≤ r₁ := by
  rw [mul_nonneg_iff_of_pos_left hc]; exact ⟨fun h ↦ by nlinarith,
    fun h ↦ mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr hr2.le)⟩
private lemma pquad (l₂ l₃ b c : ℝ) (hs : -(l₂ + l₃) = b) (hp : l₂ * l₃ = c) :
    X ^ 2 + C b * X + C c = (X - C l₂) * (X - C l₃) := by
  rw [← hs, ← hp]; simp only [map_neg, map_add, map_mul]; ring
private lemma cpair {a ω b r d : ℝ} {p : ℝ[X]} (hr : 0 < r) (hω : 0 < ω)
    (hp : p = (X - C d) * (X ^ 2 + C b * X + C (r ^ 2))) (hb : b = -(2 * a))
    (haω : a ^ 2 + ω ^ 2 = r ^ 2) {z₁ z₂ : ℂ}
    (hz : z₁ = a + Complex.I * ω ∧ z₂ = a - Complex.I * ω ∨
      z₁ = a - Complex.I * ω ∧ z₂ = a + Complex.I * ω) :
    z₁.im ≠ 0 ∧ z₂ = starRingEnd ℂ z₁ ∧ (p.map (algebraMap ℝ ℂ)).IsRoot z₁ ∧
      (p.map (algebraMap ℝ ℂ)).IsRoot z₂ ∧ ‖z₁‖ = r ∧ ‖z₂‖ = r := by
  have hz2 : z₂ = starRingEnd ℂ z₁ := by
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sub_eq_add_neg]
  have hri : z₁.re = a ∧ (z₁.im = ω ∨ z₁.im = -ω) := by
    rcases hz with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      simp [Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im]
  have him : z₁.im ^ 2 = ω ^ 2 := by cases hri.2 with | inl h => rw [h] | inr h => rw [h, neg_sq]
  have hnm : ‖z₁‖ = r := by
    have : ‖z₁‖ ^ 2 = r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hri.1, him, haω]
    nlinarith [norm_nonneg z₁]
  have hrt (z : ℂ) (hre : z.re = a) (hsq : z.im ^ 2 = ω ^ 2) :
      (p.map (algebraMap ℝ ℂ)).IsRoot z := by
    rw [Polynomial.IsRoot, hp]; simp only [Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Complex.coe_algebraMap]
    exact mul_eq_zero_of_right _ (Complex.ext (by simp [sq, hre, hb]; nlinarith [haω])
      (by simp [sq, hre, hb]; ring))
  exact ⟨by cases hri.2 with | inl h => rw [h]; linarith | inr h => rw [h]; linarith, hz2,
    hrt _ hri.1 him, hrt _ (by rw [hz2]; simpa using hri.1) (by rw [hz2]; simpa [neg_sq] using him),
    hnm, by rw [hz2, Complex.norm_conj, hnm]⟩
private lemma iter3 (M : Matrix (Fin 3) (Fin 3) ℝ) {l₁ l₂ l₃ c₁ c₂ c₃ : ℝ} {e₁ e₂ e₃ : Vec3}
    (h1 : matAct M e₁ = l₁ • e₁) (h2 : matAct M e₂ = l₂ • e₂) (h3 : matAct M e₃ = l₃ • e₃) (n : ℕ) :
    (matAct M)^[n] (c₁ • e₁ + c₂ • e₂ + c₃ • e₃) =
      (l₁ ^ n * c₁) • e₁ + (l₂ ^ n * c₂) • e₂ + (l₃ ^ n * c₃) • e₃ := by
  induction n with | zero => simp | succ _ ih =>
    rw [Function.iterate_succ_apply', ih, matAct_add, matAct_add, matAct_smul, matAct_smul,
      matAct_smul, h1, h2, h3, smul_smul, smul_smul, smul_smul]; simp only [pow_succ]; ring_nf
private lemma pow_lim {q a : ℝ} (hq : |q| < 1) : Tendsto (fun n : ℕ ↦ q ^ n * a) atTop (nhds 0) :=
  by simpa using (tendsto_zero_iff_norm_tendsto_zero.mpr <| by
       simpa [norm_eq_abs, abs_pow] using
         tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg q) hq).mul_const a
private lemma iter3_lim {M : Matrix (Fin 3) (Fin 3) ℝ} {l₁ l₂ l₃ : ℝ} (hl3 : l₃ ≠ 0)
    (h13 : |l₁| < |l₃|) (h23 : |l₂| < |l₃|) {e₁ e₂ e₃ : Vec3} (he1 : matAct M e₁ = l₁ • e₁)
    (he2 : matAct M e₂ = l₂ • e₂) (he3 : matAct M e₃ = l₃ • e₃) (c₁ c₂ c₃ : ℝ) :
    Tendsto (fun n : ℕ ↦ (l₃ ^ n)⁻¹ • (matAct M)^[n] (c₁ • e₁ + c₂ • e₂ + c₃ • e₃))
      atTop (nhds (c₃ • e₃)) := by
  have h1 := pow_lim (q := l₁ / l₃) (a := c₁) (by rwa [abs_div, div_lt_one (abs_pos.mpr hl3)])
  have h2 := pow_lim (q := l₂ / l₃) (a := c₂) (by rwa [abs_div, div_lt_one (abs_pos.mpr hl3)])
  have hs := ((h1.smul_const e₁).add (h2.smul_const e₂)).add (tendsto_const_nhds (x := c₃ • e₃))
  simp only [zero_smul, zero_add] at hs; refine hs.congr fun n ↦ ?_
  rw [iter3 M he1 he2 he3 n, smul_add, smul_add, smul_smul, smul_smul, smul_smul,
    inv_mul_cancel_left₀ (pow_ne_zero n hl3)]
  congr 2 <;> congr 1 <;> rw [div_pow] <;> field_simp [pow_ne_zero n hl3]
private lemma iter_pw {r : ℝ} {s : BranchSymbol} {u : Vec3}
    (h : ∀ n, (matAct (bToBMatrix r s))^[n] u ∈ branchCone r s) (n : ℕ) :
    (piecewiseBToB r)^[n] u = (matAct (bToBMatrix r s))^[n] u := by
  induction n with | zero => rfl | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      piecewiseBToB_eq_matAct_of_mem_branchCone (h k)]
private lemma norm_lim_smul {v : Vec3} (hv : v ≠ 0) {a : ℝ} (ha : 0 < a) {w : ℕ → Vec3}
    {c : ℕ → ℝ} (hc : ∀ n, 0 < c n) (hw : Tendsto (fun n ↦ (c n)⁻¹ • w n) atTop (nhds (a • v))) :
    Tendsto (fun n ↦ ‖w n‖⁻¹ • w n) atTop (nhds (‖v‖⁻¹ • v)) := by
  have h := (hw.norm.inv₀ (norm_ne_zero_iff.mpr (smul_ne_zero ha.ne' hv))).smul hw
  rw [norm_smul, norm_eq_abs, abs_of_pos ha, smul_smul,
    show (a * ‖v‖)⁻¹ * a = ‖v‖⁻¹ by field_simp [ha.ne']] at h; refine h.congr fun n ↦ ?_
  rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr (hc n)), mul_inv, inv_inv, smul_smul]
  congr 1; field_simp [(hc n).ne']
private lemma eig_of_span {M : Matrix (Fin 3) (Fin 3) ℝ} {lam : ℝ} {v : Vec3}
    (h : eigenspace (matActLin M) lam = ℝ ∙ v) : matAct M v = lam • v :=
  mem_eigenspace_iff.mp (h ▸ Submodule.subset_span rfl)
private lemma eig_span {M : Matrix (Fin 3) (Fin 3) ℝ} {lam : ℝ} {v : Vec3}
    (hv : matAct M v = lam • v) (hsol : ∀ u, matAct M u = lam • u → ∃ c : ℝ, u = c • v) :
    eigenspace (matActLin M) lam = ℝ ∙ v := by
  ext u; rw [mem_eigenspace_iff, Submodule.mem_span_singleton, matActLin_apply]
  refine ⟨fun h ↦ let ⟨c, hc⟩ := hsol u h; ⟨c, hc.symm⟩, ?_⟩
  rintro ⟨c, rfl⟩; rw [matAct_smul, hv, smul_comm]
private lemma isCompl_lp {v : Vec3} {P : Submodule ℝ Vec3} (f : Vec3 → ℝ)
    (hP : ∀ u, u ∈ P ↔ f u = 0) (hfv : f v ≠ 0) (hfsub : ∀ u c, f (u - c • v) = f u - c * f v)
    (hfsm : ∀ c, f (c • v) = c * f v) : IsCompl (ℝ ∙ v) P := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨eq_bot_iff.mpr fun u ⟨h1, h2⟩ ↦ ?_, eq_top_iff.mpr fun u _ ↦ ?_⟩
  · rcases Submodule.mem_span_singleton.mp h1 with ⟨c, rfl⟩
    have h0 := (hP _).mp h2; rw [hfsm] at h0; simp [(mul_eq_zero.mp h0).resolve_right hfv]
  · exact Submodule.mem_sup.mpr ⟨(f u / f v) • v, Submodule.smul_mem _ _
      (Submodule.subset_span rfl), u - (f u / f v) • v,
      (hP _).mpr (by rw [hfsub, div_mul_cancel₀ _ hfv, sub_self]), by abel⟩
private lemma span_plane2 {p q z₀ t : ℝ} (hp : p ≠ 0) (ht : t ≠ 0) {P : Submodule ℝ Vec3}
    (h1 : vec3Mk p q z₀ ∈ P) (h2 : vec3Mk 0 t 0 ∈ P) (hz : ∀ u ∈ P, u 2 = u 0 / p * z₀) :
    Submodule.span ℝ {vec3Mk p q z₀, vec3Mk 0 t 0} = P := by
  refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ by rcases hv with rfl | rfl <;> assumption)
    fun u hu ↦ ?_
  rw [show u = (u 0 / p) • vec3Mk p q z₀ + ((u 1 - u 0 / p * q) / t) • vec3Mk 0 t 0 from vec3_ext
    (by simp; field_simp [hp]) (by simp; field_simp [ht]; ring) (by simp [hz u hu])]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
private lemma neg_of_step {g : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hs : ∀ n, g (n + 1) ≤ g n - δ) :
    ∃ n, g n < 0 := by
  have hb : ∀ n : ℕ, g n ≤ g 0 - n * δ := fun n ↦ by
    induction n with | zero => simp | succ k ih => rw [Nat.cast_succ]; linarith [hs k]
  obtain ⟨n, hn⟩ := exists_nat_gt (g 0 / δ); exact ⟨n, by linarith [hb n, (div_lt_iff₀ hδ).mp hn]⟩
private lemma rec2_escape {c : ℝ} {v : ℕ → ℝ} (hc : c < 1) (hv : ∀ n, 0 < v n)
    (hrec : ∀ n, v (n + 2) ≤ 2 * c * v (n + 1) - v n) : False := by
  let d (n : ℕ) := v (n + 1) - v n
  have hd (n : ℕ) : d (n + 1) - d n ≤ 2 * (c - 1) * v (n + 1) := by dsimp [d]; linarith [hrec n]
  by_cases hge : ∀ k, 0 ≤ d k
  · have hvg (k : ℕ) : v 0 ≤ v k := by
      induction k with | zero => rfl | succ m ih => linarith [show 0 ≤ v (m + 1) - v m from hge m]
    obtain ⟨k, hk⟩ := neg_of_step (g := d) (by nlinarith [hv 0] : 0 < 2 * (1 - c) * v 0) fun m ↦
      by linarith [hd m, mul_le_mul_of_nonpos_left (hvg (m + 1)) (by linarith : 2 * (c - 1) ≤ 0)]
    linarith [hge k]
  · push Not at hge; rcases hge with ⟨k, hdk⟩
    have hdl : ∀ m, d (k + m) ≤ d k := Nat.rec le_rfl fun m ih ↦ le_trans (by
      rw [show k + m.succ = k + m + 1 by omega]
      linarith [hd (k + m), mul_neg_of_neg_of_pos (sub_neg.mpr hc) (hv (k + m + 1))]) ih
    obtain ⟨m, hm⟩ := neg_of_step (g := fun m ↦ v (k + m)) (neg_pos.mpr hdk) fun m ↦ by
      linarith [hdl m, show d (k + m) = v (k + (m + 1)) - v (k + m) from rfl]
    linarith [hv (k + m)]
/-! ### Proposition 5.1: Spectral study of $P_1$ and $J$-transfer to $P_3$ -/
/-- Discriminant $\Delta_{P_1}(r) = \frac{\alpha^2}{4}(r^2 - 14r + 1)$ of $\chi_{P_1}$. -/
def discP1 (r : ℝ) : ℝ := α r ^ 2 / 4 * (r ^ 2 - 14 * r + 1)
theorem discP1_def (r : ℝ) : discP1 r = α r ^ 2 / 4 * (r ^ 2 - 14 * r + 1) := rfl
/-- First real eigenvalue $\lambda_{P_1,1}(r) = r^2$ of $P_1$. -/
def eigvalP1_1 (r : ℝ) : ℝ := r ^ 2
theorem eigvalP1_1_def (r : ℝ) : eigvalP1_1 r = r ^ 2 := rfl
/-- Second real eigenvalue $\lambda_{P_1,2}(r)$ of $P_1$ on $(0, 7 - 4\sqrt{3}]$. -/
def eigvalP1_2 (r : ℝ) : ℝ := (r ^ 2 - 6 * r + 1 - (r + 1) * sqrt (r ^ 2 - 14 * r + 1)) / 8
theorem eigvalP1_2_def (r : ℝ) :
    eigvalP1_2 r = (r ^ 2 - 6 * r + 1 - (r + 1) * sqrt (r ^ 2 - 14 * r + 1)) / 8 := rfl
/-- Third (dominant) real eigenvalue $\lambda_{P_1,3}(r)$ of $P_1$. -/
def eigvalP1_3 (r : ℝ) : ℝ := (r ^ 2 - 6 * r + 1 + (r + 1) * sqrt (r ^ 2 - 14 * r + 1)) / 8
theorem eigvalP1_3_def (r : ℝ) :
    eigvalP1_3 r = (r ^ 2 - 6 * r + 1 + (r + 1) * sqrt (r ^ 2 - 14 * r + 1)) / 8 := rfl
/-- Complex eigenvalue $\lambda_{P_1,2}(r)$ of $P_1$ on $(7 - 4\sqrt{3}, 1]$. -/
def eigvalP1Complex_2 (r : ℝ) : ℂ :=
  ((r ^ 2 - 6 * r + 1) / 8 : ℝ) - Complex.I * ((r + 1) * sqrt |r ^ 2 - 14 * r + 1| / 8 : ℝ)
theorem eigvalP1Complex_2_def (r : ℝ) : eigvalP1Complex_2 r =
    ((r ^ 2 - 6 * r + 1) / 8 : ℝ) - Complex.I * ((r + 1) * sqrt |r ^ 2 - 14 * r + 1| / 8 : ℝ) := rfl
/-- Complex conjugate eigenvalue $\lambda_{P_1,3}(r)$ of $P_1$ on $(7 - 4\sqrt{3}, 1]$. -/
def eigvalP1Complex_3 (r : ℝ) : ℂ :=
  ((r ^ 2 - 6 * r + 1) / 8 : ℝ) + Complex.I * ((r + 1) * sqrt |r ^ 2 - 14 * r + 1| / 8 : ℝ)
theorem eigvalP1Complex_3_def (r : ℝ) : eigvalP1Complex_3 r =
    ((r ^ 2 - 6 * r + 1) / 8 : ℝ) + Complex.I * ((r + 1) * sqrt |r ^ 2 - 14 * r + 1| / 8 : ℝ) := rfl
/-- Dominant eigenvector $(2r, \alpha + \sqrt{\alpha^2 - 4r}, 0)$ of $P_1$. -/
def domVecP1 (r : ℝ) : Vec3 := vec3Mk (2 * r) (α r + sqrt (α r ^ 2 - 4 * r)) 0
theorem domVecP1_def (r : ℝ) : domVecP1 r = vec3Mk (2 * r) (α r + sqrt (α r ^ 2 - 4 * r)) 0 := rfl
/-- Characteristic polynomial $\chi_{P_1}(X) = (X - r^2)(X^2 + (2r - \alpha^2)X + r^2)$. -/
theorem charpoly_bToBMatrix1 (r : ℝ) : (bToBMatrix1 r).charpoly =
    (X - C (r ^ 2)) * (X ^ 2 + C (2 * r - restitutionAlpha r ^ 2) * X + C (r ^ 2)) := by
  simp [Matrix.charpoly, Matrix.det_fin_three, bToBMatrix1_def, map_ofNat]; ring
/-- On $[0, 1]$, $\Delta_{P_1}(r) \geq 0$ if and only if $r \leq 7 - 4\sqrt{3}$. -/
theorem discP1_nonneg_iff {r : ℝ} (hr : r ∈ Set.Icc 0 1) : 0 ≤ discP1 r ↔ r ≤ 7 - 4 * sqrt 3 := by
  have hα := restitutionAlpha_pos (by linarith [hr.1] : -1 < r); rw [discP1_def, q14]
  exact q_le_iff (by positivity) (by nlinarith [hr.2, sqrt_nonneg 3])
/-- On $(0, 1]$, $\Delta_{P_1}(r) > 0$ if and only if $r < 7 - 4\sqrt{3}$. -/
theorem discP1_pos_iff {r : ℝ} (hr : r ∈ Set.Ioc 0 1) : 0 < discP1 r ↔ r < 7 - 4 * sqrt 3 := by
  have hα := restitutionAlpha_pos (by linarith [hr.1] : -1 < r)
  rw [discP1_def, mul_pos_iff_of_pos_left (by positivity), q14]
  exact ⟨fun h ↦ by nlinarith [hr.2, sqrt_nonneg 3], fun h ↦
    mul_pos_of_neg_of_neg (sub_neg.mpr h) (by nlinarith [hr.2, sqrt_nonneg 3])⟩
/-- Complete real linear factorization of $\chi_{P_1}$ on $(0, 7 - 4\sqrt{3}]$. -/
theorem charpoly_bToBMatrix1_real_factor {r : ℝ} (hr : r ∈ Set.Ioc 0 (7 - 4 * sqrt 3)) :
    (P₁ r).charpoly = (X - C (eigvalP1_1 r)) * (X - C (eigvalP1_2 r)) * (X - C (eigvalP1_3 r)) :=
  by rw [charpoly_bToBMatrix1, eigvalP1_1_def, mul_assoc]; congr 1
     exact pquad _ _ _ _ (by rw [eigvalP1_2_def, eigvalP1_3_def, restitutionAlpha_def]; ring)
       (by rw [eigvalP1_2_def, eigvalP1_3_def]
           linear_combination -((r + 1) ^ 2 / 64) * sq_sqrt (q14_nn hr))
/-- Ordering $0 < \lambda_{P_1,1} < \lambda_{P_1,2} \leq \lambda_{P_1,3}$ on $(0, 7-4\sqrt{3}]$. -/
theorem eigvalP1_ordering_Ioc {r : ℝ} (hr : r ∈ Set.Ioc 0 (7 - 4 * sqrt 3)) :
    0 < eigvalP1_1 r ∧ eigvalP1_1 r < eigvalP1_2 r ∧ eigvalP1_2 r ≤ eigvalP1_3 r := by
  have hq := q14_nn hr; set s := sqrt (r ^ 2 - 14 * r + 1); have hsn : 0 ≤ s := sqrt_nonneg _
  refine ⟨by rw [eigvalP1_1_def]; exact sq_pos_of_pos hr.1, ?_,
    by rw [eigvalP1_2_def, eigvalP1_3_def]; nlinarith [hr.1]⟩
  rw [eigvalP1_1_def, eigvalP1_2_def]
  have : 0 < -7 * r ^ 2 - 6 * r + 1 := by nlinarith [hr.1, hr.2.trans_lt r1b.2, hq]
  have : (-7 * r ^ 2 - 6 * r + 1) ^ 2 - ((r + 1) * s) ^ 2 = 48 * r ^ 2 * (r + 1) ^ 2 := by
    linear_combination -(r + 1) ^ 2 * sq_sqrt hq
  nlinarith [hr.1, (by positivity [hr.1] : 0 < 48 * r ^ 2 * (r + 1) ^ 2)]
/-- Strict ordering of real eigenvalues of $P_1$ on $(0, 7 - 4\sqrt{3})$. -/
theorem eigvalP1_ordering_Ioo {r : ℝ} (hr : r ∈ Set.Ioo 0 (7 - 4 * sqrt 3)) :
    0 < eigvalP1_1 r ∧ eigvalP1_1 r < eigvalP1_2 r ∧ eigvalP1_2 r < eigvalP1_3 r := by
  have ⟨h1, h2, _⟩ := eigvalP1_ordering_Ioc ⟨hr.1, hr.2.le⟩; have := sqrt_pos.mpr (q14_pos hr)
  exact ⟨h1, h2, by rw [eigvalP1_2_def, eigvalP1_3_def]; nlinarith [hr.1]⟩
private lemma eigP1_quad {r s : ℝ} (hr : r ∈ Set.Ioc 0 (7 - 4 * sqrt 3))
    (hs : s ^ 2 = α r ^ 2 - 4 * r) : eigenspace (matActLin (P₁ r))
      ((α r ^ 2 - 2 * r + α r * s) / 2) = ℝ ∙ vec3Mk (2 * r) (α r + s) 0 := by
  have hα := restitutionAlpha_pos (by linarith [hr.1] : -1 < r)
  set lam := (α r ^ 2 - 2 * r + α r * s) / 2
  have hne : lam ≠ r ^ 2 := by
    have : |s| = sqrt (α r ^ 2 - 4 * r) := by rw [← sqrt_sq_eq_abs, hs]
    have h2 := (eigvalP1_ordering_Ioc hr).2.1; rw [eigvalP1_1_def, show eigvalP1_2 r =
      (α r ^ 2 - 2 * r - α r * sqrt (α r ^ 2 - 4 * r)) / 2 by
      rw [eigvalP1_2_def, sq4, restitutionAlpha_def]; ring] at h2
    dsimp only [lam]; nlinarith [hα, neg_abs_le s]
  refine eig_span (vec3_ext (by simp [matAct_bToBMatrix1, lam]; ring)
    (by simp only [matAct_bToBMatrix1, vec3Mk_smul, vec3Mk_apply_zero, vec3Mk_apply_one,
          vec3Mk_apply_two, lam]; linear_combination -(α r / 2) * hs)
    (by simp [matAct_bToBMatrix1])) fun u hu ↦ ?_
  rw [matAct_bToBMatrix1] at hu; have h0 := congrArg (· 0) hu; have h2 := congrArg (· 2) hu
  simp only [vec3Mk_apply_zero, vec3Mk_apply_two, PiLp.smul_apply, smul_eq_mul] at h0 h2
  have hu2 : u 2 = 0 := (mul_eq_zero.mp (by linarith : (r ^ 2 - lam) * u 2 = 0)).resolve_left
    (sub_ne_zero.mpr hne.symm)
  have hk : r * (2 * u 1) = (α r + s) * u 0 := by dsimp only [lam] at h0; nlinarith
  exact ⟨u 0 / (2 * r), vec3_ext (by simp; field_simp [hr.1.ne'])
    (by simp; field_simp [hr.1.ne']; linarith) (by simp [hu2])⟩
/-- Endpoint Jordan degeneracy of $P_1$ at $r = 7 - 4\sqrt{3}$ (`Span{(2r, α, 0)}`). -/
theorem eigvalP1_endpoint_jordan : let r := 7 - 4 * sqrt 3
    r ∈ Set.Ioc 0 (7 - 4 * sqrt 3) ∧ eigvalP1_2 r = eigvalP1_3 r ∧ eigvalP1_2 r = r ∧
      eigenspace (matActLin (P₁ r)) (eigvalP1_2 r) = ℝ ∙ vec3Mk (2 * r) (α r) 0 := by
  intro r; have hm : r ∈ Set.Ioc 0 (7 - 4 * sqrt 3) := ⟨r1b.1, le_rfl⟩
  have hq0 : r ^ 2 - 14 * r + 1 = 0 := by rw [q14]; ring
  have hl2 : eigvalP1_2 r = r := by rw [eigvalP1_2_def, hq0, sqrt_zero]; linarith
  have he := eigP1_quad (s := 0) hm (by rw [a4, hq0]; ring)
  rw [show (α r ^ 2 - 2 * r + α r * 0) / 2 = eigvalP1_2 r by linarith [a4 r, hq0, hl2],
    add_zero] at he
  exact ⟨hm, hl2.trans (by rw [eigvalP1_3_def, hq0, sqrt_zero]; linarith), hl2, he⟩
/-- Complex conjugate eigenvalues of $P_1$ on $(7 - 4\sqrt{3}, 1]$. -/
theorem eigvalP1Complex_properties {r : ℝ} (hr : r ∈ Set.Ioc (7 - 4 * sqrt 3) 1) :
    (eigvalP1Complex_2 r).im ≠ 0 ∧ eigvalP1Complex_3 r = starRingEnd ℂ (eigvalP1Complex_2 r) ∧
      ((P₁ r).charpoly.map (algebraMap ℝ ℂ)).IsRoot (eigvalP1Complex_2 r) ∧
      ((P₁ r).charpoly.map (algebraMap ℝ ℂ)).IsRoot (eigvalP1Complex_3 r) ∧
      ‖eigvalP1Complex_2 r‖ = r ∧ ‖eigvalP1Complex_3 r‖ = r ∧
      ∀ lam : ℝ, (P₁ r).charpoly.IsRoot lam ↔ lam = r ^ 2 := by
  have hrp := r1b.1.trans hr.1; have hqn := q14_neg hr; set s := sqrt |r ^ 2 - 14 * r + 1|
  have hsq : s ^ 2 = -(r ^ 2 - 14 * r + 1) := by rw [sq_sqrt (abs_nonneg _), abs_of_neg hqn]
  have hsp : 0 < s := sqrt_pos.mpr (abs_pos.mpr hqn.ne)
  set a := (r ^ 2 - 6 * r + 1) / 8; set ω := (r + 1) * s / 8; have hω : 0 < ω := by positivity
  have hb : 2 * r - α r ^ 2 = -(2 * a) := by rw [restitutionAlpha_def]; dsimp only [a]; ring
  have haω : a ^ 2 + ω ^ 2 = r ^ 2 := by
    dsimp only [a, ω]; linear_combination ((r + 1) ^ 2 / 64) * hsq
  have ⟨h1, h2, h3, h4, h5, h6⟩ := cpair hrp hω (charpoly_bToBMatrix1 r) hb haω
    (Or.inr ⟨eigvalP1Complex_2_def r, eigvalP1Complex_3_def r⟩)
  refine ⟨h1, h2, h3, h4, h5, h6, fun lam ↦ ?_⟩; rw [Polynomial.IsRoot, charpoly_bToBMatrix1]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  have hqp : 0 < lam ^ 2 + (2 * r - α r ^ 2) * lam + r ^ 2 := by
    rw [hb, ← haω]; nlinarith [sq_nonneg (lam - a), sq_pos_of_pos hω]
  exact ⟨fun h ↦ h.resolve_right hqp.ne', Or.inl⟩
/-- Strict modulus ordering $0 < \lambda_{P_1,1} < |\lambda_{P_1,2}|$ on $(7 - 4\sqrt{3}, 1)$. -/
theorem eigvalP1_modulus_ordering_Ioo {r : ℝ} (hr : r ∈ Set.Ioo (7 - 4 * sqrt 3) 1) :
    0 < eigvalP1_1 r ∧ eigvalP1_1 r < ‖eigvalP1Complex_2 r‖ := by
  rw [eigvalP1_1_def, (eigvalP1Complex_properties ⟨hr.1, hr.2.le⟩).2.2.2.2.1]
  exact ⟨sq_pos_of_pos (r1b.1.trans hr.1), by nlinarith [r1b.1.trans hr.1, hr.2]⟩
/-- At the elastic endpoint $r = 1$, $\lambda_{P_1,1}(1) = |\lambda_{P_1,2}(1)| = 1$. -/
theorem eigvalP1_modulus_eq_at_one :
    (1 : ℝ) ∈ Set.Ioc (7 - 4 * sqrt 3) 1 ∧ eigvalP1_1 1 = ‖eigvalP1Complex_2 1‖ := ⟨⟨r1b.2, le_rfl⟩,
  by rw [eigvalP1_1_def, (eigvalP1Complex_properties ⟨r1b.2, le_rfl⟩).2.2.2.2.1]; norm_num⟩
/-- On $(0, 1]$, the $\lambda_{P_1,1}$-eigenspace is $\mathrm{Span}\{(\alpha, r+1, 3\alpha)\}$. -/
theorem eigenspace_bToBMatrix1_eigval1 {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    eigenspace (matActLin (P₁ r)) (eigvalP1_1 r) = ℝ ∙ vec3Mk (α r) (r + 1) (3 * α r) := by
  have hα := restitutionAlpha_pos (by linarith [hr.1] : -1 < r); rw [eigvalP1_1_def]
  refine eig_span (by apply vec3_ext <;> simp [matAct_bToBMatrix1, restitutionAlpha_def] <;> ring)
    fun u hu ↦ ?_
  rw [matAct_bToBMatrix1] at hu; have h0 := congrArg (· 0) hu; have h1 := congrArg (· 1) hu
  simp only [vec3Mk_apply_zero, vec3Mk_apply_one, PiLp.smul_apply, smul_eq_mul,
    restitutionAlpha_def] at h0 h1
  have hrp : 0 < r * (r + 1) := by positivity [hr.1]
  have hu1 : u 1 = 2 * u 0 := by nlinarith
  exact ⟨u 0 / α r, vec3_ext (by simp; field_simp [hα.ne'])
    (by simp [hu1]; field_simp [hα.ne']; rw [restitutionAlpha_def]; ring)
    (by simp [show u 2 = 3 * u 0 by rw [hu1] at h1; nlinarith]; field_simp [hα.ne'])⟩
/-- The plane $\{z = 0\}$ is invariant under $P_1$. -/
theorem planeZZero_invariant_bToBMatrix1 (r : ℝ) : planeZZero ∈ invtSubmodule (matActLin (P₁ r)) :=
  by rw [mem_invtSubmodule_iff_forall_mem_of_mem]; intro u hu; rw [mem_planeZZero_iff] at hu ⊢
     rw [matActLin_apply, matAct_bToBMatrix1, vec3Mk_apply_two, hu]; ring
/-- On $(0, 1]$, $\mathrm{Span}\{(\alpha, r + 1, 3\alpha)\}$ and $\{z = 0\}$ are complementary. -/
theorem isCompl_eigenspace1_planeZZero {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    IsCompl (ℝ ∙ vec3Mk (α r) (r + 1) (3 * α r)) planeZZero := by
  have hα := restitutionAlpha_pos (by linarith [hr.1] : -1 < r)
  exact isCompl_lp (· 2) mem_planeZZero_iff (by simp [hα.ne']) (fun _ _ ↦ by simp) (fun _ ↦ by simp)
/-- $\lambda_{P_1,2}$-eigenspace $\mathrm{Span}\{(2r, \alpha - \sqrt{\alpha^2 - 4r}, 0)\}$. -/
theorem eigenspace_bToBMatrix1_eigval2 {r : ℝ} (hr : r ∈ Set.Ioo 0 (7 - 4 * sqrt 3)) :
    eigenspace (matActLin (P₁ r)) (eigvalP1_2 r) =
      ℝ ∙ vec3Mk (2 * r) (α r - sqrt (α r ^ 2 - 4 * r)) 0 := by
  rw [show eigvalP1_2 r = (α r ^ 2 - 2 * r + α r * (-sqrt (α r ^ 2 - 4 * r))) / 2 by
      rw [eigvalP1_2_def, sq4, restitutionAlpha_def]; ring, sub_eq_add_neg (α r)]
  exact eigP1_quad ⟨hr.1, hr.2.le⟩ (by rw [neg_sq, sq_sqrt (by rw [a4]; linarith [q14_pos hr])])
/-- $\lambda_{P_1,3}$-eigenspace $\mathrm{Span}\{(2r, \alpha + \sqrt{\alpha^2 - 4r}, 0)\}$. -/
theorem eigenspace_bToBMatrix1_eigval3 {r : ℝ} (hr : r ∈ Set.Ioo 0 (7 - 4 * sqrt 3)) :
    eigenspace (matActLin (P₁ r)) (eigvalP1_3 r) =
      ℝ ∙ vec3Mk (2 * r) (α r + sqrt (α r ^ 2 - 4 * r)) 0 := by
  rw [show eigvalP1_3 r = (α r ^ 2 - 2 * r + α r * sqrt (α r ^ 2 - 4 * r)) / 2 by
      rw [eigvalP1_3_def, sq4, restitutionAlpha_def]; ring]
  exact eigP1_quad ⟨hr.1, hr.2.le⟩ (sq_sqrt (by rw [a4]; linarith [q14_pos hr]))
/-- Real/imaginary basis of $\{z = 0\}$ giving Eq. (5.9) for $P_1$ on $(7 - 4\sqrt{3}, 1]$. -/
theorem bToBMatrix1_complex_similarity {r : ℝ} (hr : r ∈ Set.Ioc (7 - 4 * sqrt 3) 1) :
    let u2Re := vec3Mk (2 * r) (α r) 0; let u2Im := vec3Mk 0 (-sqrt |r ^ 2 - 14 * r + 1| / 2) 0
    let a := (r ^ 2 - 6 * r + 1) / 8; let ω := (r + 1) * sqrt |r ^ 2 - 14 * r + 1| / 8
    Submodule.span ℝ {u2Re, u2Im} = planeZZero ∧
      matAct (P₁ r) u2Re = a • u2Re + ω • u2Im ∧ matAct (P₁ r) u2Im = -ω • u2Re + a • u2Im := by
  intro u₁ u₂ a ω; have hrp := r1b.1.trans hr.1; have hqn := q14_neg hr
  set s := sqrt |r ^ 2 - 14 * r + 1|; have hsp : 0 < s := sqrt_pos.mpr (abs_pos.mpr hqn.ne)
  have hsq : s ^ 2 = -(r ^ 2 - 14 * r + 1) := by rw [sq_sqrt (abs_nonneg _), abs_of_neg hqn]
  refine ⟨span_plane2 (by positivity) (by linarith) (by simp) (by simp)
      (fun u hu ↦ by rw [mem_planeZZero_iff] at hu; simp [hu]),
    vec3_ext (by simp [matAct_bToBMatrix1, u₁, u₂, a, ω, restitutionAlpha_def]; ring)
      (by simp only [matAct_bToBMatrix1, u₁, u₂, a, ω, vec3Mk_smul, vec3Mk_add, vec3Mk_apply_zero,
            vec3Mk_apply_one, vec3Mk_apply_two, restitutionAlpha_def]
          linear_combination ((r + 1) / 16) * hsq) (by simp [matAct_bToBMatrix1, u₁, u₂]),
    by apply vec3_ext <;> simp [matAct_bToBMatrix1, u₁, u₂, a, ω, restitutionAlpha_def] <;> ring⟩
/-- Characteristic polynomial equality $\chi_{P_3} = \chi_{P_1}$ via $P_3 = J P_1 J$. -/
theorem charpoly_bToBMatrix3 (r : ℝ) : (bToBMatrix3 r).charpoly = (bToBMatrix1 r).charpoly := by
  rw [← revMatrixJ_conj_bToBMatrix1, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc,
    revMatrixJ_mul_self, Matrix.one_mul]
/-- Eigenspace transfer via $J$: $Ju \in E_\lambda(P_3) \iff u \in E_\lambda(P_1)$. -/
theorem mem_eigenspace_bToBMatrix3_iff (r lam : ℝ) (u : Vec3) :
    matAct revMatrixJ u ∈ eigenspace (matActLin (P₃ r)) lam ↔
      u ∈ eigenspace (matActLin (P₁ r)) lam := by
  simp only [mem_eigenspace_iff, matActLin_apply, ← revMatrixJ_conj_bToBMatrix1, ← matAct_mul,
    Matrix.mul_assoc, revMatrixJ_mul_self, Matrix.mul_one, ← matAct_smul]
  exact ⟨fun h ↦ by simpa only [← matAct_mul, ← Matrix.mul_assoc, revMatrixJ_mul_self,
      Matrix.one_mul, matAct_one] using congrArg (matAct revMatrixJ) h,
    fun h ↦ by rw [matAct_mul, h]⟩
/-! ### Proposition 5.3: Spectral study of $P_2$ -/
/-- Discriminant $\Delta_{P_2}(r) = \alpha^2 (r^2 - 6r + 1)$ of $\chi_{P_2}$. -/
def discP2 (r : ℝ) : ℝ := α r ^ 2 * (r ^ 2 - 6 * r + 1)
theorem discP2_def (r : ℝ) : discP2 r = α r ^ 2 * (r ^ 2 - 6 * r + 1) := rfl
/-- First real eigenvalue $\lambda_{P_2,1}(r) = r$ of $P_2$. -/
def eigvalP2_1 (r : ℝ) : ℝ := r
theorem eigvalP2_1_def (r : ℝ) : eigvalP2_1 r = r := rfl
/-- Second real eigenvalue $\lambda_{P_2,2}(r) = r - \alpha^2 + \alpha\sqrt{\alpha^2 - 2r}$. -/
def eigvalP2_2 (r : ℝ) : ℝ := r - α r ^ 2 + α r * sqrt (α r ^ 2 - 2 * r)
theorem eigvalP2_2_def (r : ℝ) : eigvalP2_2 r = r - α r ^ 2 + α r * sqrt (α r ^ 2 - 2 * r) := rfl
/-- Third real eigenvalue $\lambda_{P_2,3}(r) = r - \alpha^2 - \alpha\sqrt{\alpha^2 - 2r}$. -/
def eigvalP2_3 (r : ℝ) : ℝ := r - α r ^ 2 - α r * sqrt (α r ^ 2 - 2 * r)
theorem eigvalP2_3_def (r : ℝ) : eigvalP2_3 r = r - α r ^ 2 - α r * sqrt (α r ^ 2 - 2 * r) := rfl
/-- Complex eigenvalue $\lambda_{P_2,2}(r) = (r - \alpha^2) + i\alpha\sqrt{|\alpha^2 - 2r|}$. -/
def eigvalP2Complex_2 (r : ℝ) : ℂ := ↑(r - α r ^ 2) + Complex.I * ↑(α r * sqrt |α r ^ 2 - 2 * r|)
theorem eigvalP2Complex_2_def (r : ℝ) : eigvalP2Complex_2 r =
    (r - α r ^ 2 : ℝ) + Complex.I * (α r * sqrt |α r ^ 2 - 2 * r| : ℝ) := rfl
/-- Conjugate eigenvalue $\lambda_{P_2,3}(r) = (r - \alpha^2) - i\alpha\sqrt{|\alpha^2 - 2r|}$. -/
def eigvalP2Complex_3 (r : ℝ) : ℂ := ↑(r - α r ^ 2) - Complex.I * ↑(α r * sqrt |α r ^ 2 - 2 * r|)
theorem eigvalP2Complex_3_def (r : ℝ) : eigvalP2Complex_3 r =
    (r - α r ^ 2 : ℝ) - Complex.I * (α r * sqrt |α r ^ 2 - 2 * r| : ℝ) := rfl
/-- Characteristic polynomial $\chi_{P_2}(X) = (X - r)(X^2 + (2\alpha^2 - 2r)X + r^2)$. -/
theorem charpoly_bToBMatrix2 (r : ℝ) : (bToBMatrix2 r).charpoly =
    (X - C r) * (X ^ 2 + C (2 * restitutionAlpha r ^ 2 - 2 * r) * X + C (r ^ 2)) := by
  simp [Matrix.charpoly, Matrix.det_fin_three, bToBMatrix2_def, map_ofNat]; ring
/-- On $[0, 1]$, $\Delta_{P_2}(r) \geq 0$ if and only if $r \leq 3 - 2\sqrt{2}$. -/
theorem discP2_nonneg_iff {r : ℝ} (hr : r ∈ Set.Icc 0 1) : 0 ≤ discP2 r ↔ r ≤ 3 - 2 * sqrt 2 := by
  have hα := restitutionAlpha_pos (by linarith [hr.1] : -1 < r); rw [discP2_def, q6]
  exact q_le_iff (by positivity) (by nlinarith [hr.2, sqrt_nonneg 2])
/-- Complete real linear factorization of $\chi_{P_2}$ on $(0, 3 - 2\sqrt{2}]$. -/
theorem charpoly_bToBMatrix2_real_factor {r : ℝ} (hr : r ∈ Set.Ioc 0 (3 - 2 * sqrt 2)) :
    (P₂ r).charpoly = (X - C (eigvalP2_1 r)) * (X - C (eigvalP2_2 r)) * (X - C (eigvalP2_3 r)) :=
  by have hq : 0 ≤ α r ^ 2 - 2 * r := by
       rw [a2, q6]; linarith [mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hr.2)
         (by nlinarith [hr.2, r2b.2] : r - (3 + 2 * sqrt 2) ≤ 0)]
     rw [charpoly_bToBMatrix2, eigvalP2_1_def, mul_assoc]; congr 1
     refine pquad _ _ _ _ (by rw [eigvalP2_2_def, eigvalP2_3_def]; ring) ?_
     rw [eigvalP2_2_def, eigvalP2_3_def]; linear_combination -α r ^ 2 * sq_sqrt hq
/-- Ordering of real eigenvalues of $P_2$ on $(0, 3 - 2\sqrt{2})$. -/
theorem eigvalP2_ordering_Ioo {r : ℝ} (hr : r ∈ Set.Ioo 0 (3 - 2 * sqrt 2)) :
    eigvalP2_3 r < eigvalP2_2 r ∧ eigvalP2_2 r < 0 ∧
      |eigvalP2_2 r| < eigvalP2_1 r ∧ eigvalP2_1 r < |eigvalP2_3 r| := by
  have hα := restitutionAlpha_pos (by linarith [hr.1] : -1 < r); have hq := q6_pos hr
  set s := sqrt (α r ^ 2 - 2 * r); have hs : 0 < s := sqrt_pos.mpr hq
  have hsq := sq_sqrt hq.le; have hltα : s < α r := by nlinarith [hr.1]
  have h2n : eigvalP2_2 r < 0 := by
    have : r - α r ^ 2 < 0 := by rw [restitutionAlpha_def]; nlinarith [hr.2, r2b.2]
    have : (α r * s) ^ 2 < (r - α r ^ 2) ^ 2 := by rw [mul_pow, hsq]; nlinarith [sq_pos_of_pos hr.1]
    rw [eigvalP2_2_def]; nlinarith
  have h32 : eigvalP2_3 r < eigvalP2_2 r := by rw [eigvalP2_3_def, eigvalP2_2_def]; nlinarith
  exact ⟨h32, h2n, by rw [abs_of_neg h2n, eigvalP2_1_def, eigvalP2_2_def]; nlinarith,
    by rw [abs_of_neg (h32.trans h2n), eigvalP2_1_def, eigvalP2_3_def]; nlinarith⟩
/-- Endpoint coincidence of $P_2$ eigenvalues at $r = 3 - 2\sqrt{2}$. -/
theorem eigvalP2_endpoint_eq : let r := 3 - 2 * sqrt 2
    r ∈ Set.Ioc 0 (3 - 2 * sqrt 2) ∧ eigvalP2_3 r = eigvalP2_2 r ∧
      |eigvalP2_2 r| = eigvalP2_1 r ∧ eigvalP2_1 r = |eigvalP2_3 r| := by
  intro r; have hm : r ∈ Set.Ioc 0 (3 - 2 * sqrt 2) := ⟨r2b.1, le_rfl⟩
  have hq0 : α r ^ 2 - 2 * r = 0 := by rw [a2, q6]; ring
  have h2 : eigvalP2_2 r = -r := by rw [eigvalP2_2_def, hq0, sqrt_zero]; linarith
  have h3 : eigvalP2_3 r = -r := by rw [eigvalP2_3_def, hq0, sqrt_zero]; linarith
  exact ⟨hm, h3.trans h2.symm, by rw [h2, abs_neg, abs_of_pos hm.1, eigvalP2_1_def],
    by rw [h3, abs_neg, abs_of_pos hm.1, eigvalP2_1_def]⟩
/-- For $r \in (3 - 2\sqrt{2}, 1]$, $\alpha^2 - 2r < 0$. -/
theorem alpha_sq_sub_two_mul_neg_of_gt {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * sqrt 2) 1) :
    α r ^ 2 - 2 * r < 0 := by
  rw [a2, q6]; linarith [mul_neg_of_pos_of_neg (sub_pos.mpr hr.1)
    (by nlinarith [hr.2, sqrt_nonneg 2] : r - (3 + 2 * sqrt 2) < 0)]
/-- Complex conjugate eigenvalues of $P_2$ on $(3 - 2\sqrt{2}, 1]$. -/
theorem eigvalP2Complex_properties {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * sqrt 2) 1) :
    (eigvalP2Complex_2 r).im ≠ 0 ∧ eigvalP2Complex_3 r = starRingEnd ℂ (eigvalP2Complex_2 r) ∧
      ((P₂ r).charpoly.map (algebraMap ℝ ℂ)).IsRoot (eigvalP2Complex_2 r) ∧
      ((P₂ r).charpoly.map (algebraMap ℝ ℂ)).IsRoot (eigvalP2Complex_3 r) ∧
      eigvalP2_1 r = ‖eigvalP2Complex_2 r‖ ∧ ‖eigvalP2Complex_2 r‖ = ‖eigvalP2Complex_3 r‖ ∧
      ‖eigvalP2Complex_3 r‖ = r := by
  have hrp := r2b.1.trans hr.1; have hα := restitutionAlpha_pos (by linarith : -1 < r)
  have hqn := alpha_sq_sub_two_mul_neg_of_gt hr; set s := sqrt |α r ^ 2 - 2 * r|
  have hsq : s ^ 2 = -(α r ^ 2 - 2 * r) := by rw [sq_sqrt (abs_nonneg _), abs_of_neg hqn]
  have ⟨h1, h2, h3, h4, h5, h6⟩ := cpair hrp (mul_pos hα (sqrt_pos.mpr (abs_pos.mpr hqn.ne)))
    (charpoly_bToBMatrix2 r) (by ring) (by linear_combination α r ^ 2 * hsq)
    (Or.inl ⟨eigvalP2Complex_2_def r, eigvalP2Complex_3_def r⟩)
  exact ⟨h1, h2, h3, h4, by rw [eigvalP2_1_def, h5], h5.trans h6.symm, h6⟩
/-- For $r \in (0, 1]$, the $\lambda_{P_2,1}$-eigenspace is $\mathrm{Span}\{(1, 0, -1)\}$. -/
theorem eigenspace_bToBMatrix2_eigval1 {r : ℝ} (hr : r ∈ Set.Ioc 0 1) :
    eigenspace (matActLin (P₂ r)) (eigvalP2_1 r) = ℝ ∙ vec3Mk 1 0 (-1) := by
  have hα := restitutionAlpha_pos (by linarith [hr.1] : -1 < r); rw [eigvalP2_1_def]
  refine eig_span (by apply vec3_ext <;> simp [matAct_bToBMatrix2]) fun u hu ↦ ?_
  rw [matAct_bToBMatrix2] at hu; have h0 := congrArg (· 0) hu; have h1 := congrArg (· 1) hu
  simp only [vec3Mk_apply_zero, vec3Mk_apply_one, PiLp.smul_apply, smul_eq_mul] at h0 h1
  have : 0 < r * α r := mul_pos hr.1 hα; have hu1 : u 1 = 0 := by nlinarith
  exact ⟨u 0, vec3_ext (by simp) (by simp [hu1]) (by simp; rw [hu1] at h1; nlinarith)⟩
/-- The plane $\{x = z\}$ is invariant under $P_2$. -/
theorem planeXEqZ_invariant_bToBMatrix2 (r : ℝ) : planeXEqZ ∈ invtSubmodule (matActLin (P₂ r)) :=
  by rw [mem_invtSubmodule_iff_forall_mem_of_mem]; intro u hu; rw [mem_planeXEqZ_iff] at hu ⊢
     rw [matActLin_apply, matAct_bToBMatrix2, vec3Mk_apply_zero, vec3Mk_apply_two, hu]
/-- $\{x = z\}$ is orthogonal and complementary in $\mathbb{R}^3$ to $\mathrm{Span}\{(1,0,-1)\}$. -/
theorem planeXEqZ_orth_and_isCompl :
    (∀ u ∈ planeXEqZ, ⟪vec3Mk 1 0 (-1), u⟫ = 0) ∧ IsCompl (ℝ ∙ vec3Mk 1 0 (-1)) planeXEqZ :=
  ⟨fun u hu ↦ by rw [mem_planeXEqZ_iff] at hu; rw [inner_eq_sum]; simp [hu],
    isCompl_lp (fun u ↦ u 0 - u 2) (fun u ↦ by rw [mem_planeXEqZ_iff, sub_eq_zero])
      (by simp) (fun _ _ ↦ by simp; ring) (fun _ ↦ by simp; ring)⟩
private lemma eigP2_quad {r s : ℝ} (hr : r ∈ Set.Ioo 0 (3 - 2 * sqrt 2))
    (hs : s ^ 2 = α r ^ 2 - 2 * r) :
    eigenspace (matActLin (P₂ r)) (r - α r ^ 2 - α r * s) = ℝ ∙ vec3Mk r (α r + s) r := by
  have hα := restitutionAlpha_pos (by linarith [hr.1] : -1 < r); set lam := r - α r ^ 2 - α r * s
  have hne : lam ≠ r := fun heq ↦ by
    rw [show s = -α r by dsimp [lam] at heq; nlinarith, neg_sq] at hs; linarith [hr.1]
  refine eig_span (vec3_ext (by simp [matAct_bToBMatrix2, lam]; ring)
    (by simp only [matAct_bToBMatrix2, vec3Mk_smul, vec3Mk_apply_zero, vec3Mk_apply_one,
          vec3Mk_apply_two, lam]; linear_combination α r * hs)
    (by simp [matAct_bToBMatrix2, lam]; ring)) fun u hu ↦ ?_
  rw [matAct_bToBMatrix2] at hu; have h0 := congrArg (· 0) hu; have h2 := congrArg (· 2) hu
  simp only [vec3Mk_apply_zero, vec3Mk_apply_two, PiLp.smul_apply, smul_eq_mul] at h0 h2
  have hxz : u 0 = u 2 := by linarith [(mul_eq_zero.mp (by linarith :
    (r - lam) * (u 0 - u 2) = 0)).resolve_left (sub_ne_zero.mpr hne.symm)]
  have hk : r * u 1 = (α r + s) * u 0 := by dsimp only [lam] at h0; nlinarith
  exact ⟨u 0 / r, by apply vec3_ext <;> simp <;> field_simp [hr.1.ne'] <;> linarith⟩
/-- $\lambda_{P_2,2}$-eigenspace $\mathrm{Span}\{(r, \alpha - \sqrt{\alpha^2 - 2r}, r)\}$. -/
theorem eigenspace_bToBMatrix2_eigval2 {r : ℝ} (hr : r ∈ Set.Ioo 0 (3 - 2 * sqrt 2)) :
    eigenspace (matActLin (P₂ r)) (eigvalP2_2 r) = ℝ ∙ vec3Mk r (α r - sqrt (α r ^ 2 - 2 * r)) r :=
  by rw [show eigvalP2_2 r = r - α r ^ 2 - α r * (-sqrt (α r ^ 2 - 2 * r)) by
         rw [eigvalP2_2_def]; ring, sub_eq_add_neg (α r)]
     exact eigP2_quad hr (by rw [neg_sq, sq_sqrt (q6_pos hr).le])
/-- $\lambda_{P_2,3}$-eigenspace $\mathrm{Span}\{(r, \alpha + \sqrt{\alpha^2 - 2r}, r)\}$. -/
theorem eigenspace_bToBMatrix2_eigval3 {r : ℝ} (hr : r ∈ Set.Ioo 0 (3 - 2 * sqrt 2)) :
    eigenspace (matActLin (P₂ r)) (eigvalP2_3 r) = ℝ ∙ vec3Mk r (α r + sqrt (α r ^ 2 - 2 * r)) r :=
  eigvalP2_3_def r ▸ eigP2_quad hr (sq_sqrt (q6_pos hr).le)
/-- Real/imaginary basis of $\{x = z\}$ giving Eq. (5.23) for $P_2$ on $(3 - 2\sqrt{2}, 1]$. -/
theorem bToBMatrix2_complex_similarity {r : ℝ} (hr : r ∈ Set.Ioc (3 - 2 * sqrt 2) 1) :
    let u2Re := vec3Mk r (α r) r; let u2Im := vec3Mk 0 (-sqrt |α r ^ 2 - 2 * r|) 0
    let a := r - α r ^ 2; let ω := α r * sqrt |α r ^ 2 - 2 * r|
    Submodule.span ℝ {u2Re, u2Im} = planeXEqZ ∧
      matAct (P₂ r) u2Re = a • u2Re - ω • u2Im ∧ matAct (P₂ r) u2Im = ω • u2Re + a • u2Im := by
  intro u2Re u2Im a ω; have hrp := r2b.1.trans hr.1; have hqn := alpha_sq_sub_two_mul_neg_of_gt hr
  set s := sqrt |α r ^ 2 - 2 * r|; have hsp : 0 < s := sqrt_pos.mpr (abs_pos.mpr hqn.ne)
  have hsq : s ^ 2 = -(α r ^ 2 - 2 * r) := by rw [sq_sqrt (abs_nonneg _), abs_of_neg hqn]
  refine ⟨span_plane2 hrp.ne' (neg_ne_zero.mpr hsp.ne') (by simp) (by simp)
      (fun u hu ↦ by rw [mem_planeXEqZ_iff] at hu; rw [← hu, div_mul_cancel₀ _ hrp.ne']),
    vec3_ext (by simp [matAct_bToBMatrix2, u2Re, u2Im, a, ω]; ring)
      (by simp only [matAct_bToBMatrix2, u2Re, u2Im, a, ω, vec3Mk_smul, vec3Mk_sub,
            vec3Mk_apply_zero, vec3Mk_apply_one, vec3Mk_apply_two]
          linear_combination -α r * hsq) (by simp [matAct_bToBMatrix2, u2Re, u2Im, a, ω]; ring),
    by apply vec3_ext <;> simp [matAct_bToBMatrix2, u2Re, u2Im, a, ω] <;> ring⟩
/-! ### Section 5.2: Dynamical applications on branch cones -/
/-- `domVecP1 r` has $\alpha y - x > 0$ and lies in `closure (branchCone r .one)`. -/
theorem domVecP1_mem_closure_branchCone_one {r : ℝ} (hr : r ∈ Set.Ioc 0 (7 - 4 * sqrt 3)) :
    0 < α r * (domVecP1 r) 1 - (domVecP1 r) 0 ∧ domVecP1 r ∈ closure (branchCone r .one) := by
  have hsw : 0 < α r * (domVecP1 r) 1 - (domVecP1 r) 0 := by
    have ⟨h1, h12, h23⟩ := eigvalP1_ordering_Ioc hr
    rw [show α r * (domVecP1 r) 1 - (domVecP1 r) 0 = 2 * eigvalP1_3 r by
      rw [domVecP1_def, vec3Mk_apply_zero, vec3Mk_apply_one, eigvalP1_3_def, sq4,
        restitutionAlpha_def]; ring]; linarith
  refine ⟨hsw, Metric.mem_closure_iff.mpr fun ε hε ↦ ⟨domVecP1 r + (-(ε / 2)) • basisEz, ?_, ?_⟩⟩
  · have hα := restitutionAlpha_pos (by linarith [hr.1] : -1 < r); rw [mem_branchCone_one_iff]
    simp only [domVecP1_def, basisEz_def, vec3Mk_smul, vec3Mk_add, vec3Mk_apply_zero,
      vec3Mk_apply_one, vec3Mk_apply_two, mul_zero, mul_one, add_zero, zero_add]
    exact ⟨by linarith [hr.1], by linarith, by linarith [sqrt_nonneg (α r ^ 2 - 4 * r)],
      by simpa [domVecP1_def] using hsw⟩
  · have : ‖basisEz‖ ^ 2 = 1 := by rw [norm_sq_eq_sum, basisEz_def]; norm_num
    rw [dist_eq_norm, show domVecP1 r - (domVecP1 r + (-(ε / 2)) • basisEz) = (ε / 2) • basisEz by
        rw [sub_add_cancel_left, neg_smul, neg_neg], norm_smul, norm_eq_abs,
      abs_of_pos (by linarith)]; nlinarith [norm_nonneg basisEz]
/-- Nonempty open invariant $U \subseteq \mathrm{branchCone}(r, 1)$ converging to `domVecP1 r`. -/
theorem exists_open_subset_branchCone_one_tendsto_domVecP1 {r : ℝ}
    (hr : r ∈ Set.Ioo 0 (7 - 4 * sqrt 3)) :
    ∃ U : Set Vec3, IsOpen U ∧ U.Nonempty ∧ U ⊆ branchCone r .one ∧
      ∀ u ∈ U, (∀ n : ℕ, (piecewiseBToB r)^[n] u ∈ branchCone r .one) ∧
        Tendsto (fun n ↦ (sphericalBToB r)^[n] u) atTop (nhds (‖domVecP1 r‖⁻¹ • domVecP1 r)) := by
  have hrp := hr.1; have hα := restitutionAlpha_pos (by linarith : -1 < r)
  have hq : 0 < α r ^ 2 - 4 * r := by rw [a4]; linarith [q14_pos hr]
  set s := sqrt (α r ^ 2 - 4 * r); have hs : 0 < s := sqrt_pos.mpr hq
  have hsα : s < α r := by have := sq_sqrt hq.le; nlinarith
  have hrα : r < α r := by rw [restitutionAlpha_def]; linarith [hr.2.trans r1b.2]
  set e₁ := vec3Mk (α r) (r + 1) (3 * α r); set e₂ := vec3Mk (2 * r) (α r - s) 0
  set e₃ := vec3Mk (2 * r) (α r + s) 0; have ⟨hl1p, hl12, hl23⟩ := eigvalP1_ordering_Ioo hr
  have hl2p := hl1p.trans hl12; have hl3p := hl2p.trans hl23
  have he1 := eig_of_span (eigenspace_bToBMatrix1_eigval1 ⟨hrp, hr.2.le.trans r1b.2.le⟩)
  have he2 := eig_of_span (eigenspace_bToBMatrix1_eigval2 hr)
  have he3 := eig_of_span (eigenspace_bToBMatrix1_eigval3 hr)
  let c₁ (u : Vec3) := u 2 / (3 * α r)
  let lc (a b : ℝ) (u : Vec3) :=
    (a * (u 0 - c₁ u * α r) + b * (u 1 - c₁ u * (r + 1))) / (4 * r * s)
  let c₂ := lc (α r + s) (-(2 * r)); let c₃ := lc (-(α r - s)) (2 * r)
  have hdec (u : Vec3) : u = c₁ u • e₁ + c₂ u • e₂ + c₃ u • e₃ := by
    apply vec3_ext <;> simp [e₁, e₂, e₃, c₁, c₂, c₃, lc] <;>
      field_simp [hα.ne', hrp.ne', hs.ne'] <;> ring
  set δ := min (r / (2 * α r)) (eigvalP1_3 r / (r * α r)); have hδp : 0 < δ := by positivity
  have hδ1 : δ * (2 * α r) ≤ r := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hδ2 : δ * (r * α r) ≤ eigvalP1_3 r := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let U : Set Vec3 := { u | c₁ u < 0 ∧ 0 < c₂ u ∧ 0 < c₃ u ∧ -c₁ u < δ * c₃ u }
  have hc1c : Continuous c₁ := (coord_cont 2).div_const _
  have hlc (a b : ℝ) : Continuous (lc a b) := ((continuous_const.mul ((coord_cont 0).sub
    (hc1c.mul continuous_const))).add (continuous_const.mul ((coord_cont 1).sub
    (hc1c.mul continuous_const)))).div_const _
  have inCone {a₁ a₂ a₃ : ℝ} (ha1 : a₁ < 0) (ha2 : 0 < a₂) (ha3 : 0 < a₃) (hb : -a₁ < δ * a₃) :
      a₁ • e₁ + a₂ • e₂ + a₃ • e₃ ∈ branchCone r .one := by
    have := mul_lt_mul_of_pos_right hb (by positivity : 0 < 2 * α r)
    have := mul_lt_mul_of_pos_right hb (mul_pos hrp hα)
    have := mul_le_mul_of_nonneg_right hδ1 ha3.le; have := mul_le_mul_of_nonneg_right hδ2 ha3.le
    rw [mem_branchCone_one_iff]; simp only [PiLp.add_apply, vec3Mk_smul, vec3Mk_apply_zero,
      vec3Mk_apply_one, vec3Mk_apply_two, e₁, e₂, e₃, mul_zero, add_zero]
    refine ⟨by nlinarith, by nlinarith,
      by rw [show r + 1 = 2 * α r by rw [restitutionAlpha_def]; ring]; nlinarith, ?_⟩
    rw [show α r * (a₁ * (r + 1) + a₂ * (α r - s) + a₃ * (α r + s)) -
        (a₁ * α r + a₂ * (2 * r) + a₃ * (2 * r)) =
        a₁ * (r * α r) + a₂ * (2 * eigvalP1_2 r) + a₃ * (2 * eigvalP1_3 r) by
      dsimp only [s]; rw [eigvalP1_2_def, eigvalP1_3_def, sq4, restitutionAlpha_def]; ring]
    nlinarith
  have hiter (u : Vec3) (hu : u ∈ U) (n : ℕ) : (matAct (P₁ r))^[n] u ∈ branchCone r .one := by
    rcases hu with ⟨hc1n, hc2p, hc3p, hc1b⟩
    rw [show (matAct (P₁ r))^[n] u = _ from hdec u ▸ iter3 _ he1 he2 he3 n]
    have hp1 := pow_pos hl1p n; have hp2 := pow_pos hl2p n; have hp3 := pow_pos hl3p n
    exact inCone (mul_neg_of_pos_of_neg hp1 hc1n) (mul_pos hp2 hc2p) (mul_pos hp3 hc3p)
      (by nlinarith [pow_le_pow_left₀ hl1p.le (hl12.trans hl23).le n,
            mul_lt_mul_of_pos_left hc1b hp1, mul_pos hδp hc3p])
  refine ⟨U, (isOpen_lt hc1c continuous_const).inter <|
    (isOpen_lt continuous_const (hlc _ _)).inter <| (isOpen_lt continuous_const (hlc _ _)).inter <|
    isOpen_lt hc1c.neg (continuous_const.mul (hlc _ _)), ?_, fun u hu ↦ hiter u hu 0, fun u hu ↦ ?_⟩
  · set w₀ := (-(δ / 2)) • e₁ + e₂ + e₃
    have hw : c₁ w₀ = -(δ / 2) ∧ c₂ w₀ = 1 ∧ c₃ w₀ = 1 := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [c₁, c₂, c₃, lc, w₀, e₁, e₂, e₃] <;>
        field_simp [hα.ne', hrp.ne', hs.ne'] <;> ring
    exact ⟨w₀, by rw [hw.1]; linarith, by rw [hw.2.1]; norm_num, by rw [hw.2.2]; norm_num,
      by rw [hw.1, hw.2.2]; linarith⟩
  · have hit (n : ℕ) : (piecewiseBToB r)^[n] u = (matAct (P₁ r))^[n] u := by
      simpa only [bToBMatrix_one] using iter_pw (s := .one) (fun k ↦ by
        rw [bToBMatrix_one]; exact hiter u hu k) n
    refine ⟨fun n ↦ by rw [hit n]; exact hiter u hu n, ?_⟩
    have he3ne : e₃ ≠ 0 := fun h ↦ by have := congrArg (· 0) h; simp [e₃] at this; linarith
    have hsc := (iter3_lim hl3p.ne'
      (by rw [abs_of_pos hl1p, abs_of_pos hl3p]; exact hl12.trans hl23)
      (by rw [abs_of_pos hl2p, abs_of_pos hl3p]; exact hl23) he1 he2 he3 (c₁ u) (c₂ u) (c₃ u)).congr
      fun n ↦ by rw [← hdec u, ← hit n]
    rw [domVecP1_def]; exact (norm_lim_smul he3ne hu.2.2.1 (fun n ↦ pow_pos hl3p n) hsc).congr'
      (by filter_upwards [eventually_ne_atTop 0] with n hn
          exact (sphericalBToB_iterate_of_ne_zero r u hn).symm)
/-- Single-step escape from `branchCone r .one` for $r \geq 3 - 2\sqrt{2}$. -/
theorem bToBMatrix1_single_step_escape {r : ℝ} (hr : 3 - 2 * sqrt 2 ≤ r) (hr_le : r ≤ 1)
    {u : Vec3} (hu : u ∈ branchCone r .one) :
    α r * (matAct (P₁ r) u) 1 - (matAct (P₁ r) u) 0 < 0 ∧ piecewiseBToB r u ∉ branchCone r .one :=
  by have hrp := r2b.1.trans_le hr; have hα := restitutionAlpha_pos (by linarith : -1 < r)
     have hle : α r ^ 2 - 2 * r ≤ 0 := by
       rw [a2, q6]; linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr)
         (by nlinarith [hr_le, sqrt_nonneg 2] : r - (3 + 2 * sqrt 2) ≤ 0)]
     rcases (mem_branchCone_one_iff r u).mp hu with ⟨hx, hz, _, hsw⟩
     have hneg : α r * (matAct (P₁ r) u) 1 - (matAct (P₁ r) u) 0 < 0 := by
       rw [show α r * (matAct (P₁ r) u) 1 - (matAct (P₁ r) u) 0 =
         (α r ^ 2 - 2 * r) * (α r * u 1 - u 0) - r * u 0 + r * α r ^ 2 * u 2 by
         rw [matAct_bToBMatrix1, vec3Mk_apply_zero, vec3Mk_apply_one]; ring]
       linarith [mul_nonpos_of_nonpos_of_nonneg hle hsw.le, mul_pos hrp hx,
         mul_neg_of_pos_of_neg (mul_pos hrp (sq_pos_of_pos hα)) hz]
     exact ⟨hneg, fun hm ↦ by
       rw [piecewiseBToB_eq_matAct_of_mem_branchCone hu, bToBMatrix_one, mem_branchCone_one_iff]
         at hm; linarith [hm.2.2.2]⟩
/-- Symmetric single-step escape from `branchCone r .three` for $r \geq 3 - 2\sqrt{2}$. -/
theorem bToBMatrix3_single_step_escape {r : ℝ} (hr : 3 - 2 * sqrt 2 ≤ r) (hr_le : r ≤ 1)
    {u : Vec3} (hu : u ∈ branchCone r .three) :
    0 < α r * (matAct (P₃ r) u) 1 - (matAct (P₃ r) u) 2 ∧ piecewiseBToB r u ∉ branchCone r .three :=
  by have ⟨hneg, _⟩ := bToBMatrix1_single_step_escape hr hr_le (u := particleRev u)
       (by rw [particleRev_mem_branchCone_iff, BranchSymbol.swap13_one]; exact hu)
     have hact : particleRev (matAct (P₁ r) (particleRev u)) = matAct (P₃ r) u := by
       rw [← bToBMatrix_one, particleRev_matAct_bToBMatrix, BranchSymbol.swap13_one,
         particleRev_particleRev, bToBMatrix_three]
     refine ⟨by rw [← hact, particleRev_apply_one, particleRev_apply_two]; linarith, fun hm ↦ ?_⟩
     rw [piecewiseBToB_eq_matAct_of_mem_branchCone hu, bToBMatrix_three,
       mem_branchCone_three_iff, ← hact, particleRev_apply_one, particleRev_apply_two] at hm
     linarith [hm.2.2.2]
/-- Finite-time escape from `branchCone r .one` for $r \in (7 - 4\sqrt{3}, 1]$. -/
theorem bToBMatrix1_finite_time_escape {r : ℝ} (hr : r ∈ Set.Ioc (7 - 4 * sqrt 3) 1)
    {u : Vec3} (hu : u ∈ branchCone r .one) : ∃ n ≥ 1, (matAct (P₁ r))^[n] u ∉ branchCone r .one :=
  by have hrp := r1b.1.trans hr.1; have hα := restitutionAlpha_pos (by linarith : -1 < r)
     by_contra hall; push Not at hall; let w (n : ℕ) := (matAct (P₁ r))^[n] u
     have hmem (n : ℕ) := (mem_branchCone_one_iff r (w n)).mp <|
       (by cases n with | zero => exact hu | succ k => exact hall (k + 1) (by omega))
     refine rec2_escape (c := (α r ^ 2 - 2 * r) / (2 * r)) (v := fun n ↦ (w n) 0 / r ^ n)
       ((div_lt_one (by positivity)).mpr (by linarith [a4 r, q14_neg hr]))
       (fun n ↦ div_pos (hmem n).1 (pow_pos hrp n)) fun n ↦ ?_
     have hid : (w (n + 2)) 0 = (α r ^ 2 - 2 * r) * (w (n + 1)) 0 - r ^ 2 * (w n) 0 +
         r ^ 2 * α r ^ 2 * (w n) 2 := by
       simp only [w, Function.iterate_succ_apply', matAct_bToBMatrix1, vec3Mk_apply_zero,
         vec3Mk_apply_one, vec3Mk_apply_two]; ring
     rw [div_le_iff₀ (pow_pos hrp (n + 2)),
       show (2 * ((α r ^ 2 - 2 * r) / (2 * r)) * ((w (n + 1)) 0 / r ^ (n + 1)) -
         (w n) 0 / r ^ n) * r ^ (n + 2) = (α r ^ 2 - 2 * r) * (w (n + 1)) 0 - r ^ 2 * (w n) 0 by
         rw [pow_succ, pow_succ]; field_simp [hrp.ne']; ring]
     linarith [hid, mul_neg_of_pos_of_neg (by positivity : 0 < r ^ 2 * α r ^ 2) (hmem n).2.1]
/-- Unique eigenbasis decomposition of $u \in \mathbb{R}^3$ for $P_2$ on $(0, 3 - 2\sqrt{2})$. -/
theorem bToBMatrix2_hyperbolic_decomp {r : ℝ} (hr : r ∈ Set.Ioo 0 (3 - 2 * sqrt 2)) (u : Vec3) :
    let s := sqrt (α r ^ 2 - 2 * r); let e₁ := vec3Mk 1 0 (-1)
    let e₂ := vec3Mk r (α r - s) r; let e₃ := vec3Mk r (α r + s) r
    ∃! c : ℝ × ℝ × ℝ, u = c.1 • e₁ + c.2.1 • e₂ + c.2.2 • e₃ := by
  intro s e₁ e₂ e₃; have hs : 0 < s := sqrt_pos.mpr (q6_pos hr); set c₁ := (u 0 - u 2) / 2
  set c₂ := ((α r + s) * (u 0 + u 2) / 2 - r * u 1) / (2 * r * s)
  set c₃ := (r * u 1 - (α r - s) * (u 0 + u 2) / 2) / (2 * r * s)
  refine ⟨(c₁, c₂, c₃), by apply vec3_ext <;> simp [e₁, e₂, e₃, c₁, c₂, c₃] <;>
    field_simp [hr.1.ne', hs.ne'] <;> ring, ?_⟩
  rintro ⟨a₁, a₂, a₃⟩ rfl
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only [c₁, c₂, c₃] <;>
    simp [e₁, e₂, e₃] <;> field_simp [hr.1.ne', hs.ne'] <;> ring
/-- Hyperbolic $P_2$ escape on $(0, 3 - 2\sqrt{2})$ when $c_3 \neq 0$. -/
theorem bToBMatrix2_hyperbolic_escape_of_dom_ne_zero {r : ℝ}
    (hr : r ∈ Set.Ioo 0 (3 - 2 * sqrt 2)) {u : Vec3} {c₁ c₂ c₃ : ℝ} (hc₃ : c₃ ≠ 0)
    (hu : u = c₁ • vec3Mk 1 0 (-1) + c₂ • vec3Mk r (α r - sqrt (α r ^ 2 - 2 * r)) r +
      c₃ • vec3Mk r (α r + sqrt (α r ^ 2 - 2 * r)) r) :
    ∃ n : ℕ, (matAct (P₂ r))^[n] u ∉ quadrantCone := by
  set s := sqrt (α r ^ 2 - 2 * r); set e₁ := vec3Mk 1 0 (-1)
  set e₂ := vec3Mk r (α r - s) r; set e₃ := vec3Mk r (α r + s) r
  have ⟨hl32, hl2n, hlt1, hlt3⟩ := eigvalP2_ordering_Ioo hr; have hl3n := hl32.trans hl2n; rw [hu]
  have he1 := eig_of_span (eigenspace_bToBMatrix2_eigval1 ⟨hr.1, hr.2.le.trans r2b.2.le⟩)
  have hv := iter3_lim hl3n.ne (by rw [abs_of_pos (eigvalP2_1_def r ▸ hr.1)]; exact hlt3)
    (hlt1.trans hlt3) he1 (eig_of_span (eigenspace_bToBMatrix2_eigval2 hr))
    (eig_of_span (eigenspace_bToBMatrix2_eigval3 hr)) c₁ c₂ c₃
  have hpos : 0 < (c₃ • e₃) 0 * (c₃ • e₃) 2 := by
    simp only [e₃, vec3Mk_smul, vec3Mk_apply_zero, vec3Mk_apply_two]
    exact mul_self_pos.mpr (mul_ne_zero hc₃ hr.1.ne')
  obtain ⟨n, hn⟩ := (((((coord_cont 0).mul (coord_cont 2)).tendsto (c₃ • e₃)).comp hv).eventually
    (Ioi_mem_nhds hpos)).exists
  simp only [Function.comp_apply, Pi.mul_apply, PiLp.smul_apply, smul_eq_mul] at hn
  refine ⟨n, fun hm ↦ ?_⟩; rw [mem_quadrantCone_iff] at hm
  set w := (matAct (P₂ r))^[n] (c₁ • e₁ + c₂ • e₂ + c₃ • e₃)
  rw [show ((eigvalP2_3 r ^ n)⁻¹ * w 0) * ((eigvalP2_3 r ^ n)⁻¹ * w 2) =
    ((eigvalP2_3 r ^ n)⁻¹) ^ 2 * (w 0 * w 2) by ring] at hn
  linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (eigvalP2_3 r ^ n)⁻¹)
    (mul_nonpos_of_nonneg_of_nonpos hm.1 hm.2)]
/-- Stable-manifold counterexample for $P_2$ on $(0, 3 - 2\sqrt{2})$ in `branchCone r .two`. -/
theorem bToBMatrix2_stable_manifold_counterexample {r : ℝ} (hr : r ∈ Set.Ioo 0 (3 - 2 * sqrt 2)) :
    ∃ u ∈ posBilliardDomainX, u ∉ (ℝ ∙ vec3Mk 1 0 (-1)) ∧ u 1 ≠ 0 ∧
      (∀ n : ℕ, (matAct (P₂ r))^[n] u ∈ branchCone r .two ∧ ((matAct (P₂ r))^[n] u) 1 ≠ 0 ∧
        (piecewiseBToB r)^[n] u = (matAct (P₂ r))^[n] u) ∧
      Tendsto (fun n ↦ (sphericalBToB r)^[n] u) atTop
        (nhds (‖vec3Mk 1 0 (-1)‖⁻¹ • vec3Mk 1 0 (-1))) := by
  have hrp := hr.1; have hα := restitutionAlpha_pos (by linarith : -1 < r); have hq := q6_pos hr
  have hr1 : r < 1 := hr.2.trans r2b.2; set s := sqrt (α r ^ 2 - 2 * r)
  have hsα : s < α r := by have := sq_sqrt hq.le; nlinarith [sqrt_nonneg (α r ^ 2 - 2 * r)]
  set e₁ := vec3Mk 1 0 (-1); set e₂ := vec3Mk r (α r - s) r
  have ⟨_, hl2n, hlt1, _⟩ := eigvalP2_ordering_Ioo hr; have hl1p : 0 < eigvalP2_1 r := hrp
  have hl2b : -eigvalP2_2 r < r := by rwa [abs_of_neg hl2n, eigvalP2_1_def] at hlt1
  have he1 := eig_of_span (eigenspace_bToBMatrix2_eigval1 ⟨hrp, hr1.le⟩)
  have he2 := eig_of_span (eigenspace_bToBMatrix2_eigval2 hr)
  set w := e₁ + (1 / 2 : ℝ) • e₂
  have hwne : w ≠ 0 := fun h ↦ by
    have : 1 + (1 / 2 : ℝ) * r = 0 := by simpa [w, e₁, e₂] using congrArg (· 0) h
    linarith
  have hwnp := norm_pos_iff.mpr hwne; set u := ‖w‖⁻¹ • w
  have hun : ‖u‖ = 1 := by
    rw [norm_smul, norm_eq_abs, abs_of_pos (inv_pos.mpr hwnp), inv_mul_cancel₀ hwnp.ne']
  have hitw (n : ℕ) : (matAct (P₂ r))^[n] w =
      eigvalP2_1 r ^ n • (e₁ + ((eigvalP2_2 r / eigvalP2_1 r) ^ n * (1 / 2)) • e₂) := by
    have h := iter3 (P₂ r) (c₁ := 1) (c₂ := 1 / 2) (c₃ := 0) he1 he2 he2 n
    simp only [one_smul, zero_smul, add_zero, mul_one, mul_zero] at h
    rw [h, smul_add, smul_smul, div_pow]; congr 2; field_simp [(pow_pos hl1p n).ne']
  have hitu : ∀ n, (matAct (P₂ r))^[n] u = ‖w‖⁻¹ • (matAct (P₂ r))^[n] w := Nat.rec rfl fun k ih ↦
    by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, matAct_smul]
  have hub (n : ℕ) : (matAct (P₂ r))^[n] u ∈ branchCone r .two ∧ ((matAct (P₂ r))^[n] u) 1 ≠ 0 := by
    rw [hitu n, hitw n, smul_smul]; have hc := mul_pos (inv_pos.mpr hwnp) (pow_pos hl1p n)
    set q := (eigvalP2_2 r / eigvalP2_1 r) ^ n * (1 / 2)
    have hq1 : |eigvalP2_2 r / eigvalP2_1 r| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _)
      (by rw [abs_div, abs_of_pos hl1p, div_le_one hl1p]; exact hlt1.le)
    have hqb : |q| ≤ 1 / 2 := by
      dsimp only [q]; rw [abs_mul, abs_pow, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith
    rcases abs_le.mp hqb with ⟨hql, hqu⟩; refine ⟨smul_mem_branchCone hc ?_, ?_⟩
    · rw [mem_branchCone_two_iff]; simp only [e₁, e₂, vec3Mk_add, vec3Mk_smul, vec3Mk_apply_zero,
        vec3Mk_apply_one, vec3Mk_apply_two]
      have : 0 < α r * (α r - s) - r ∧ α r * (α r - s) - r < r := by
        rw [eigvalP2_2_def] at hl2n hl2b; constructor <;> linarith
      exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
    · simp only [PiLp.smul_apply, PiLp.add_apply, vec3Mk_apply_one, e₁, e₂, smul_eq_mul, zero_add]
      exact mul_ne_zero hc.ne' (mul_ne_zero (mul_ne_zero
        (pow_ne_zero n (div_ne_zero hl2n.ne hl1p.ne')) (by norm_num)) (by linarith))
  have hueq (n : ℕ) : (piecewiseBToB r)^[n] u = (matAct (P₂ r))^[n] u := by
    simpa only [bToBMatrix_two] using iter_pw (s := .two) (fun k ↦ by
      rw [bToBMatrix_two]; exact (hub k).1) n
  have hu1ne : u 1 ≠ 0 := by simpa using (hub 0).2
  refine ⟨u, ?_, ?_, hu1ne, fun n ↦ ⟨(hub n).1, (hub n).2, hueq n⟩, ?_⟩
  · have h0 := (hub 0).1; simp only [Function.iterate_zero_apply, mem_branchCone_two_iff] at h0
    rw [mem_posBilliardDomainX_iff]; exact ⟨hun, h0.1.le, h0.2.1.le⟩
  · rw [Submodule.mem_span_singleton]; rintro ⟨c, hc⟩
    have := congrArg (· 1) hc; simp [e₁] at this; exact hu1ne this.symm
  · have he1ne : e₁ ≠ 0 := fun h ↦ by have := congrArg (· 0) h; simp [e₁] at this
    have hsc := (iter3_lim hl1p.ne' (by rwa [abs_of_pos hl1p]) (by rwa [abs_of_pos hl1p])
      he2 he2 he1 (‖w‖⁻¹ * (1 / 2)) 0 ‖w‖⁻¹).congr fun n ↦ by
      rw [show (‖w‖⁻¹ * (1 / 2)) • e₂ + (0 : ℝ) • e₂ + ‖w‖⁻¹ • e₁ = u by
        simp [u, w, smul_add, smul_smul, add_comm], ← hueq n]
    exact (norm_lim_smul he1ne (inv_pos.mpr hwnp) (fun n ↦ pow_pos hl1p n) hsc).congr
      fun n ↦ (sphericalBToB_iterate_of_norm_eq_one r hun n).symm
end
end Papers.arxiv_2512_24812
