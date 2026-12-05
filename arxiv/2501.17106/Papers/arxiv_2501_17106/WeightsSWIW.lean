module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Weighted Extrapolation for Boundary Conditions for Finite Difference Methods on
   Complex Domains with Cartesian Meshes", arXiv:2501.17106 (arXiv:2501.17106v1),
   https://arxiv.org/abs/2501.17106, DOI: https://doi.org/10.1007/s10915-016-0188-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2501_17106.WeightDefs
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weighted Boundary Extrapolation and WLS Stencils: Simple and Improved Weights

Greedy stencil contiguity, non-overlapping substencils, weighted extrapolation exactness,
simple weights (SW) rates and discontinuity suboptimality, and improved weights (IW) TV
regularization and Cauchy–Schwarz bounds (`arXiv:2501.17106v1`, Baeza–Mulet–Zorío,
Sections 4.1–4.3), under standard Lean axioms.

## Source correspondence

- `weights_open.tex` (`arXiv:2501.17106v1`, and Property 1).

## Formalization Notes

- Section 4.2 (`\label{ap:SW}`, lines 488–490): $\omega_k = 1 - \mathcal{O}(h^{s_2})$ under
  $|u^{(k_0)}| \gg 0$ fails at $1 \le k < k_0$ when lower derivatives vanish ($u(t)=t^2$,
  $x_j=(-1/2+j)h$, $r=4,r_0=2,x_*=(9/2)h$, $IS_1=0$, $I_1=36h^4$, $\omega_1=0$).
- Section 4.3 (lines 634–642): $\beta = (\frac{1}{n}\sum_{j=1}^n |u_j - u_{j-1}|)^{2 r_0}$
  scales by $\mu^{2 r_0}$ (`tvBeta1D_smul`) while $IS_k,I_k$ scale by $\mu^2$, so scale
  invariance of $(IS_k + \kappa\beta)/(I_k + \kappa\beta)$ holds at $r_0 = 1$
  (`iwSigmaBeta_smul_invariant_one`) and for $\beta = \lambda^2 h^{2 r_0}$ under
  $\lambda \mapsto \mu\lambda$ (`iwSigmaBeta_param_smul_invariant`).
- Section 4.3, Property 1 (lines 668–707): line 701 uses $p_k(x_i) = u_i$ across $0 \le i \le r$
  (valid at $k = r$) and line 703 writes $I_1$ for $IS_1$; $I_1 / I_k \le 1$ and
  $IS_1 / I_k \le 1$ fail for $1 < k < r$, while Cauchy–Schwarz gives $0 \le IS_1 \le I_r$ and
  $IS_1 \le I_k^{\mathrm{loc}}$.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2501_17106

section GreedyAndRecurrence

private lemma x_lt {x : ℕ → ℝ} {r i j : ℕ} (hx : StrictMonoOn x (Set.Icc 0 r)) (hj : j ≤ r)
    (hij : i < j) : x i < x j := hx ⟨Nat.zero_le i, hij.le.trans hj⟩ ⟨Nat.zero_le j, hj⟩ hij

private lemma injOn_Icc {x : ℕ → ℝ} {r a k : ℕ} (hx : StrictMonoOn x (Set.Icc 0 r))
    (hak : a + k ≤ r) : Set.InjOn x (Finset.Icc a (a + k)) := fun i hi j hj hij ↦
  hx.injOn ⟨Nat.zero_le i, (Finset.mem_Icc.mp hi).2.trans hak⟩
    ⟨Nat.zero_le j, (Finset.mem_Icc.mp hj).2.trans hak⟩ hij

private lemma dist_lt_of_sq_le {u v w xStar : ℝ} (huv : u < v) (hvw : v < w) :
    (|w - xStar| ≤ |v - xStar| → |v - xStar| < |u - xStar|) ∧
      (|u - xStar| ≤ |v - xStar| → |v - xStar| < |w - xStar|) := ⟨fun h ↦ by
  have hsq : (w - xStar) ^ 2 ≤ (v - xStar) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hvx : v < xStar := by nlinarith
  rw [abs_of_neg (sub_neg.mpr hvx), abs_of_neg (sub_neg.mpr (huv.trans hvx))]; linarith, fun h ↦ by
  have hsq : (u - xStar) ^ 2 ≤ (v - xStar) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
  have hvx : xStar < v := by nlinarith
  rw [abs_of_pos (sub_pos.mpr hvx), abs_of_pos (sub_pos.mpr (hvx.trans hvw))]; linarith⟩

private lemma greedyStencil_inv {x : ℕ → ℝ} {r : ℕ} (hx : StrictMonoOn x (Set.Icc 0 r))
    (xStar : ℝ) : ∀ k ≤ r, ∃ a ≤ r - k, greedyStencil x r xStar k = Finset.Icc a (a + k) ∧
      ∀ i ∈ Finset.Icc a (a + k), ∀ j ∈ Finset.Icc 0 r \ Finset.Icc a (a + k),
        |x i - xStar| ≤ |x j - xStar| := by
  intro k; induction k with
  | zero =>
      intro _; have h0 : (Finset.Icc 0 r).Nonempty := ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le r)⟩
      refine ⟨greedyNextIdx x xStar (Finset.Icc 0 r),
        by simpa using (Finset.mem_Icc.mp (greedyNextIdx_mem h0)).2,
        by rw [greedyStencil_zero, add_zero, Finset.Icc_self], fun i hi j hj ↦ ?_⟩
      rw [add_zero, Finset.Icc_self, Finset.mem_singleton] at hi; subst hi
      exact greedyNextIdx_dist_le h0 (Finset.sdiff_subset hj)
  | succ k ih =>
      intro hkr; obtain ⟨a, ha_le, hJk, hdist⟩ := ih (Nat.le_of_succ_le hkr)
      let rem := Finset.Icc 0 r \ Finset.Icc a (a + k)
      have mkRem : ∀ c ≤ r, ¬ (a ≤ c ∧ c ≤ a + k) → c ∈ rem := fun c hcr hc ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, hcr⟩, by simp; omega⟩
      have hrem : rem.Nonempty := by
        rcases Nat.eq_zero_or_pos a with rfl | _
        · exact ⟨k + 1, mkRem (k + 1) (by omega) (by omega)⟩
        · exact ⟨a - 1, mkRem (a - 1) (by omega) (by omega)⟩
      let m := greedyNextIdx x xStar rem; have hm : m ∈ rem := greedyNextIdx_mem hrem
      have hm_r : m ≤ r := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hm).1).2
      have hm_not : ¬ (a ≤ m ∧ m ≤ a + k) := by simpa using (Finset.mem_sdiff.mp hm).2
      obtain ⟨b, hb, hIcc⟩ : ∃ b ≤ r - (k + 1),
          Finset.Icc b (b + (k + 1)) = insert m (Finset.Icc a (a + k)) := by
        rcases (by omega : m < a ∨ a + k < m) with hlt | hgt
        · have ha1 : a - 1 ∈ rem := mkRem (a - 1) (by omega) (by omega)
          have hm_eq : m = a - 1 := by
            by_contra hne
            have h1 := hdist a (Finset.left_mem_Icc.mpr (Nat.le_add_right a k)) _ ha1
            exact (not_le_of_gt ((dist_lt_of_sq_le (x_lt hx (by omega) (by omega : m < a - 1))
              (x_lt hx (by omega) (by omega))).1 h1)) (greedyNextIdx_dist_le hrem ha1)
          exact ⟨a - 1, by omega, by ext z; rw [Finset.mem_insert, hm_eq]; simp; omega⟩
        · have hak1 : a + k + 1 ∈ rem := mkRem (a + k + 1) (by omega) (by omega)
          have hm_eq : m = a + k + 1 := by
            by_contra hne
            have h1 := hdist (a + k) (Finset.right_mem_Icc.mpr (Nat.le_add_right a k)) _ hak1
            exact (not_le_of_gt ((dist_lt_of_sq_le (x_lt hx (by omega) (by omega))
              (x_lt hx hm_r (by omega : a + k + 1 < m))).2 h1)) (greedyNextIdx_dist_le hrem hak1)
          exact ⟨a, by omega, by ext z; rw [Finset.mem_insert, hm_eq]; simp; omega⟩
      refine ⟨b, hb, by rw [greedyStencil_succ, hJk, ← hIcc], fun i hi j hj ↦ ?_⟩
      rw [Finset.mem_sdiff] at hj
      have hj' : j ∈ rem :=
        Finset.mem_sdiff.mpr ⟨hj.1, fun h ↦ hj.2 (hIcc ▸ Finset.mem_insert_of_mem h)⟩
      rw [hIcc, Finset.mem_insert] at hi
      rcases hi with rfl | hi' <;>
        [exact greedyNextIdx_dist_le hrem hj'; exact hdist i hi' j hj']

private lemma greedyLeft_of_Icc {x : ℕ → ℝ} {r k a : ℕ} {xStar : ℝ}
    (hJk : greedyStencil x r xStar k = Finset.Icc a (a + k)) : greedyLeft x r xStar k = a := by
  rw [greedyLeft_eq_min']; simp_rw [hJk]
  exact le_antisymm (Finset.min'_le _ a (Finset.left_mem_Icc.mpr (Nat.le_add_right a k)))
    (Finset.mem_Icc.mp (Finset.min'_mem _ _)).1

/-- On strictly increasing nodes `x`, `greedyStencil x r xStar k` (`k ≤ r`) equals the contiguous
interval `Finset.Icc (greedyLeft x r xStar k) (greedyLeft x r xStar k + k)`. -/
theorem greedyStencil_eq_Icc {x : ℕ → ℝ} {r k : ℕ} (hx : StrictMonoOn x (Set.Icc 0 r))
    (xStar : ℝ) (hkr : k ≤ r) : greedyStencil x r xStar k =
      Finset.Icc (greedyLeft x r xStar k) (greedyLeft x r xStar k + k) := by
  obtain ⟨_, _, hJk, _⟩ := greedyStencil_inv hx xStar k hkr; rw [greedyLeft_of_Icc hJk, hJk]

/-- On strictly increasing nodes `x`, `greedyLeft x r xStar k ≤ r - k` for every `k ≤ r`. -/
theorem greedyLeft_le_sub {x : ℕ → ℝ} {r k : ℕ} (hx : StrictMonoOn x (Set.Icc 0 r))
    (xStar : ℝ) (hkr : k ≤ r) : greedyLeft x r xStar k ≤ r - k := by
  obtain ⟨_, ha_le, hJk, _⟩ := greedyStencil_inv hx xStar k hkr
  exact (greedyLeft_of_Icc hJk) ▸ ha_le

/-- For any node map `x` and `k ≤ r`, `(greedyStencil x r xStar k).card = k + 1`. -/
theorem greedyStencil_card (x : ℕ → ℝ) {r k : ℕ} (xStar : ℝ) (hkr : k ≤ r) :
    (greedyStencil x r xStar k).card = k + 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hk := ih (Nat.le_of_succ_le hkr)
      have hrem : (Finset.Icc 0 r \ greedyStencil x r xStar k).Nonempty := by
        rw [Finset.sdiff_nonempty]; intro hsub
        have hle := Finset.card_le_card hsub; rw [Nat.card_Icc, hk] at hle; omega
      rw [greedyStencil_succ,
        Finset.card_insert_of_notMem (Finset.mem_sdiff.mp (greedyNextIdx_mem hrem)).2, hk]

/-- At the maximal order `k = r`, the greedy stencil equals `Finset.Icc 0 r`. -/
@[simp, grind =] theorem greedyStencil_top (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) :
    greedyStencil x r xStar r = Finset.Icc 0 r :=
  Finset.eq_of_subset_of_card_le (greedyStencil_subset_Icc x r xStar r)
    (by rw [greedyStencil_card x xStar le_rfl, Nat.card_Icc]; omega)

/-- At the maximal order `k = r`, `greedyLeft x r xStar r = 0`. -/
@[simp, grind =] theorem greedyLeft_top (x : ℕ → ℝ) (r : ℕ) (xStar : ℝ) :
    greedyLeft x r xStar r = 0 := by
  rw [greedyLeft_eq_min']; simp_rw [greedyStencil_top]
  exact le_antisymm (Finset.min'_le _ 0 (Finset.left_mem_Icc.mpr (Nat.zero_le r))) (Nat.zero_le _)

/-- When `xStar ≤ x 0` on strictly increasing nodes `x`, `greedyLeft x r xStar k = 0`. -/
theorem greedyLeft_eq_zero_of_le {x : ℕ → ℝ} {r k : ℕ} (hx : StrictMonoOn x (Set.Icc 0 r))
    {xStar : ℝ} (hxStar : xStar ≤ x 0) (hkr : k ≤ r) : greedyLeft x r xStar k = 0 := by
  obtain ⟨a, ha_le, hJk, hdist⟩ := greedyStencil_inv hx xStar k hkr
  rw [greedyLeft_of_Icc hJk]; by_contra ha0
  have hle := hdist a (Finset.left_mem_Icc.mpr (Nat.le_add_right a k)) 0 (by simp; omega)
  have hlt : x 0 < x a := x_lt hx (by omega) (Nat.pos_of_ne_zero ha0)
  rw [abs_of_pos (by linarith), abs_of_nonneg (by linarith)] at hle; linarith

/-- When `x r ≤ xStar` on strictly increasing nodes `x`, `greedyLeft x r xStar k = r - k`. -/
theorem greedyLeft_eq_sub_of_ge {x : ℕ → ℝ} {r k : ℕ} (hx : StrictMonoOn x (Set.Icc 0 r))
    {xStar : ℝ} (hxStar : x r ≤ xStar) (hkr : k ≤ r) : greedyLeft x r xStar k = r - k := by
  obtain ⟨a, ha_le, hJk, hdist⟩ := greedyStencil_inv hx xStar k hkr
  rw [greedyLeft_of_Icc hJk]; by_contra hne
  have hle := hdist (a + k) (Finset.right_mem_Icc.mpr (Nat.le_add_right a k)) r (by simp; omega)
  have hlt : x (a + k) < x r := x_lt hx le_rfl (by omega)
  rw [abs_of_neg (by linarith), abs_of_nonpos (by linarith)] at hle; linarith

/-- Non-overlapping substencil guarantee: when `2 * r0 ≤ r` on strictly increasing nodes, any jump
`xDisc` leaves `{0, ..., r0}` in `(-∞, xDisc]` or `{r - r0, ..., r}` in `(xDisc, ∞)`. -/
theorem substencil_nonoverlap_discontinuity {x : ℕ → ℝ} {r r0 : ℕ} (hr0 : 2 * r0 ≤ r)
    (hx : StrictMonoOn x (Set.Icc 0 r)) (xDisc : ℝ) :
    (∀ i ∈ Finset.Icc 0 r0, x i ≤ xDisc) ∨ (∀ i ∈ Finset.Icc (r - r0) r, xDisc < x i) := by
  rcases le_or_gt (x r0) xDisc with hle | hgt
  · exact Or.inl fun i hi ↦ (hx.monotoneOn ⟨Nat.zero_le i, by have := Finset.mem_Icc.mp hi; omega⟩
      ⟨Nat.zero_le r0, by omega⟩ (Finset.mem_Icc.mp hi).2).trans hle
  · exact Or.inr fun i hi ↦ hgt.trans_le (hx.monotoneOn ⟨Nat.zero_le r0, by omega⟩
      ⟨Nat.zero_le i, (Finset.mem_Icc.mp hi).2⟩ (by have := Finset.mem_Icc.mp hi; omega))

private lemma weightedExtrapRec_eq_of_ge {p ω : ℕ → ℝ} {d r : ℕ} {c : ℝ}
    (hd : d ≤ r) (hω : d = 0 ∨ ω d = 1) (hp : ∀ k ∈ Finset.Icc d r, p k = c) :
    weightedExtrapRec p ω r = c := by
  induction r with
  | zero => obtain rfl : d = 0 := Nat.le_zero.mp hd; simpa using hp 0 (by simp)
  | succ m ih =>
      rcases eq_or_lt_of_le hd with rfl | hlt
      · rw [weightedExtrapRec_succ, hω.resolve_left (Nat.succ_ne_zero m),
          hp (m + 1) (by simp)]; ring
      · have hrec := ih (Nat.le_of_lt_succ hlt) fun k hk ↦ hp k (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
        rw [weightedExtrapRec_succ, hrec, hp (m + 1) (Finset.mem_Icc.mpr ⟨hd, le_rfl⟩)]; ring

/-- Polynomial reproduction of `weightedExtrap`: if `P.natDegree ≤ d ≤ r` on strictly increasing
nodes and `d = 0 ∨ ω d = 1`, then `weightedExtrap` evaluates to `P.eval xStar`. -/
theorem weightedExtrap_poly_eq {x : ℕ → ℝ} {r d : ℕ} (hx : StrictMonoOn x (Set.Icc 0 r))
    {P : ℝ[X]} (hP : P.natDegree ≤ d) (hdr : d ≤ r) (xStar : ℝ) {ω : ℕ → ℝ}
    (hω : d = 0 ∨ ω d = 1) :
    weightedExtrap x (fun j ↦ P.eval (x j)) r xStar ω = P.eval xStar := by
  rw [weightedExtrap_def]; refine weightedExtrapRec_eq_of_ge hdr hω fun k hk ↦ ?_
  obtain ⟨hdk, hkr⟩ := Finset.mem_Icc.mp hk
  have hak : greedyLeft x r xStar k + k ≤ r := by have := greedyLeft_le_sub hx xStar hkr; omega
  rw [extrapPoly_eq_of_natDegree_le (injOn_Icc hx hak) (hP.trans hdk)]

/-- Convex-hull stability of `weightedExtrapRec` when all weights lie in `[0, 1]`. -/
theorem weightedExtrapRec_mem_Icc {p ω : ℕ → ℝ} {r : ℕ} {a b : ℝ}
    (hω : ∀ k ∈ Finset.Icc 1 r, ω k ∈ Set.Icc 0 1) (hp : ∀ k ≤ r, p k ∈ Set.Icc a b) :
    weightedExtrapRec p ω r ∈ Set.Icc a b := by
  induction r with
  | zero => rw [weightedExtrapRec_zero]; exact hp 0 le_rfl
  | succ k ih =>
      obtain ⟨hu1, hu2⟩ := ih (fun j hj ↦ hω j
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, by have := (Finset.mem_Icc.mp hj).2; omega⟩))
        fun j hj ↦ hp j (by omega)
      obtain ⟨hp1, hp2⟩ := hp (k + 1) le_rfl
      obtain ⟨hw0, hw1⟩ := hω (k + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
      rw [weightedExtrapRec_succ]; exact ⟨by nlinarith, by nlinarith⟩

private lemma weightedExtrapRec_congr {p q ω : ℕ → ℝ} {m : ℕ} (h : ∀ k ≤ m, p k = q k) :
    weightedExtrapRec p ω m = weightedExtrapRec q ω m := by
  induction m with
  | zero => simpa [weightedExtrapRec_zero] using h 0 le_rfl
  | succ k ih => simp [weightedExtrapRec_succ, ih fun j hj ↦ h j (by omega), h (k + 1) le_rfl]

/-- Scalar homogeneity of `weightedExtrap`. -/
theorem weightedExtrap_smul (x u : ℕ → ℝ) (c : ℝ) (r : ℕ) (xStar : ℝ) (ω : ℕ → ℝ) :
    weightedExtrap x (fun j ↦ c * u j) r xStar ω = c * weightedExtrap x u r xStar ω := by
  rw [weightedExtrap_def, weightedExtrap_def]
  have hrec : ∀ (p : ℕ → ℝ) (k : ℕ),
      weightedExtrapRec (fun j ↦ c * p j) ω k = c * weightedExtrapRec p ω k := fun p k ↦ by
    induction k with | zero => simp | succ m ih => simp [weightedExtrapRec_succ, ih]; ring
  rw [← hrec]; exact weightedExtrapRec_congr fun k _ ↦ by
    rw [extrapPoly_smul, Polynomial.eval_smul, smul_eq_mul]

/-- Vertical shift equivariance of `weightedExtrap` on strictly increasing nodes. -/
theorem weightedExtrap_add_const {x : ℕ → ℝ} (u : ℕ → ℝ) (c : ℝ) {r : ℕ}
    (hx : StrictMonoOn x (Set.Icc 0 r)) (xStar : ℝ) (ω : ℕ → ℝ) :
    weightedExtrap x (fun j ↦ u j + c) r xStar ω = weightedExtrap x u r xStar ω + c := by
  rw [weightedExtrap_def, weightedExtrap_def, ← weightedExtrapRec_add_const]
  refine weightedExtrapRec_congr fun k hk ↦ ?_
  have hak : greedyLeft x r xStar k + k ≤ r := by have := greedyLeft_le_sub hx xStar hk; omega
  rw [extrapPoly_add_const c (injOn_Icc hx hak), Polynomial.eval_add, Polynomial.eval_C]

end GreedyAndRecurrence

section SimpleWeights

private lemma strictMono_unif {x : ℕ → ℝ} {x₀ h : ℝ} (r : ℕ) (hh : 0 < h)
    (hx : ∀ j, x j = x₀ + (j : ℝ) * h) : StrictMonoOn x (Set.Icc 0 r) := fun i _ j _ hij ↦ by
  rw [hx i, hx j]; have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; nlinarith

private lemma extrapPoly_congr {x u v : ℕ → ℝ} {i k : ℕ}
    (h : ∀ j ∈ Finset.Icc i (i + k), u j = v j) : extrapPoly x u i k = extrapPoly x v i k := by
  rw [extrapPoly_def, extrapPoly_def, Lagrange.interpolate_apply, Lagrange.interpolate_apply]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [h j hj]

private noncomputable def quadPoly (x₀ c₀ c₁ c₂ : ℝ) : ℝ[X] :=
  Polynomial.C c₀ + Polynomial.C c₁ * (Polynomial.X - Polynomial.C x₀) +
    Polynomial.C c₂ * (Polynomial.X - Polynomial.C x₀) ^ 2

private lemma quadPoly_natDegree_le (x₀ c₀ c₁ c₂ : ℝ) : (quadPoly x₀ c₀ c₁ c₂).natDegree ≤ 2 := by
  dsimp [quadPoly]; compute_degree!

private lemma jiangShuInd_quadPoly {x₀ h c₀ c₁ c₂ : ℝ} {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    jiangShuInd r x₀ (x₀ + (r : ℝ) * h) h (quadPoly x₀ c₀ c₁ c₂) m =
      c₁ ^ 2 * h ^ 2 + 2 * (r : ℝ) * c₁ * c₂ * h ^ 3 +
        ((4 / 3 : ℝ) * (r : ℝ) ^ 2 + if 2 ≤ m then 4 else 0) * c₂ ^ 2 * h ^ 4 := by
  let Q := quadPoly x₀ c₀ c₁ c₂; have hQdeg := quadPoly_natDegree_le x₀ c₀ c₁ c₂
  have hQ1 : Polynomial.derivative Q =
      Polynomial.C c₁ + Polynomial.C (2 * c₂) * (Polynomial.X - Polynomial.C x₀) := by
    simp [Q, quadPoly, Polynomial.derivative_pow]; ring
  have hint1 : ∫ t in x₀..(x₀ + (r : ℝ) * h), h ^ (2 * 1 - 1) *
      ((Polynomial.derivative^[1] Q).eval t) ^ 2 = h * (c₁ ^ 2 * ((r : ℝ) * h) +
        2 * c₁ * c₂ * ((r : ℝ) * h) ^ 2 + (4 / 3 : ℝ) * c₂ ^ 2 * ((r : ℝ) * h) ^ 3) := by
    rw [Function.iterate_one, hQ1]; simp only [Nat.reduceMul, Nat.add_one_sub_one, pow_one,
      intervalIntegral.integral_const_mul]; congr 1
    let G : ℝ[X] := Polynomial.C (c₁ ^ 2) * (Polynomial.X - Polynomial.C x₀) +
      Polynomial.C (2 * c₁ * c₂) * (Polynomial.X - Polynomial.C x₀) ^ 2 +
      Polynomial.C ((4 / 3 : ℝ) * c₂ ^ 2) * (Polynomial.X - Polynomial.C x₀) ^ 3
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ G.hasDerivAt t)
      (G.derivative.continuous.intervalIntegrable x₀ (x₀ + (r : ℝ) * h))
    rw [show (fun t ↦ G.derivative.eval t) = fun t ↦ (Polynomial.eval t
        (Polynomial.C c₁ + Polynomial.C (2 * c₂) * (Polynomial.X - Polynomial.C x₀))) ^ 2 by
      ext t; simp [G, Polynomial.derivative_pow]; ring] at hftc
    exact hftc.trans (by simp [G])
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [jiangShuInd_def]; rcases eq_or_lt_of_le hm with rfl | hm2
  · rw [Finset.Icc_self, Finset.sum_singleton, hint1]; simp; field_simp [hr_ne]
  · have hsplit : Finset.Icc 1 m = insert 1 (insert 2 (Finset.Icc 3 m)) := by ext ℓ; simp; omega
    have hrest : ∑ ℓ ∈ Finset.Icc 3 m, ∫ t in x₀..(x₀ + (r : ℝ) * h),
        h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] Q).eval t) ^ 2 = 0 :=
      Finset.sum_eq_zero fun ℓ hℓ ↦ by
        have hlt : Q.natDegree < ℓ :=
          hQdeg.trans_lt (by have := (Finset.mem_Icc.mp hℓ).1; omega)
        simp [Polynomial.iterate_derivative_eq_zero hlt]
    have hint2 : ∫ t in x₀..(x₀ + (r : ℝ) * h), h ^ (2 * 2 - 1) *
        ((Polynomial.derivative^[2] Q).eval t) ^ 2 = h ^ 3 * (((r : ℝ) * h) * (2 * c₂) ^ 2) := by
      rw [Function.iterate_succ_apply', Function.iterate_one, hQ1]
      simp [intervalIntegral.integral_const, smul_eq_mul]
    rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hrest, add_zero, hint1,
      hint2, ite_eq_left_iff.mpr (fun h ↦ absurd (by omega : 2 ≤ m) h)]
    field_simp [hr_ne]; ring

/-- On any uniform grid with step `h > 0`, every degree-1 substencil smoothness indicator of order
`m ≥ 1` equals `(u (j + 1) - u j) ^ 2`. -/
theorem subSmoothInd_one_uniform {x u : ℕ → ℝ} {x₀ h : ℝ} {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hh : 0 < h) (hx : ∀ j, x j = x₀ + (j : ℝ) * h) (j : ℕ) :
    subSmoothInd x u r m 1 j = (u (j + 1) - u j) ^ 2 := by
  let s := (u (j + 1) - u j) / h; let Q := quadPoly x₀ (u j - s * (j : ℝ) * h) s 0
  have hinj := injOn_Icc (strictMono_unif (j + 1) hh hx) le_rfl
  have hQdeg : Q.natDegree ≤ 1 := by
    dsimp [Q, quadPoly]; simp only [map_zero, zero_mul, add_zero]; compute_degree!
  have hcongr : extrapPoly x u j 1 = extrapPoly x (fun i ↦ Q.eval (x i)) j 1 :=
    extrapPoly_congr fun i hi ↦ by
      rcases eq_or_ne j i with rfl | _
      · simp [Q, quadPoly, hx j]; ring
      · obtain rfl : i = j + 1 := by have := Finset.mem_Icc.mp hi; omega
        simp [Q, quadPoly, hx (j + 1), s]; field_simp [hh.ne']; ring
  rw [subSmoothInd_def, hcongr, extrapPoly_eq_of_natDegree_le hinj hQdeg,
    show x 1 - x 0 = h by rw [hx 1, hx 0]; simp, show x 0 = x₀ by rw [hx 0]; simp, hx r,
    jiangShuInd_quadPoly hr hm]; dsimp [s]; field_simp [hh.ne']; ring

private lemma one_sub_pow_le_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : ℕ) :
    1 - x ^ n ≤ (n : ℝ) * (1 - x) := by
  induction n with
  | zero => simp
  | succ m ih =>
      have := mul_le_mul hx1 ih (sub_nonneg.mpr (pow_le_one₀ hx0 hx1)) zero_le_one
      rw [show 1 - x ^ (m + 1) = (1 - x) + x * (1 - x ^ m) by ring]; push_cast; linarith

/-- Full Simple Weights (SW) stencil schedule using uncapped weights up to `r0` and unit-capped
weights from `r0 + 1` upward. -/
noncomputable def swStencilWeight (x u : ℕ → ℝ) (r r0 : ℕ) (xStar ε : ℝ) (s₁ s₂ k : ℕ) : ℝ :=
  if k ≤ r0 then
    swWeight false (minSubSmoothInd x u r r0 k) (globalSmoothInd x u r xStar k) ε s₁ s₂
  else swWeight true (minSubSmoothInd x u r r0 r0) (globalSmoothInd x u r xStar k) ε s₁ s₂

theorem swStencilWeight_def (x u : ℕ → ℝ) (r r0 : ℕ) (xStar ε : ℝ) (s₁ s₂ k : ℕ) :
    swStencilWeight x u r r0 xStar ε s₁ s₂ k =
      if k ≤ r0 then
        swWeight false (minSubSmoothInd x u r r0 k) (globalSmoothInd x u r xStar k) ε s₁ s₂
      else swWeight true (minSubSmoothInd x u r r0 r0) (globalSmoothInd x u r xStar k) ε s₁ s₂ :=
  by rfl

/-- Exact smooth-regime upper bound `1 - swWeight ≤ (1 - q ^ s₁) ^ s₂` when `0 ≤ q ≤ 1`. -/
theorem one_sub_swWeight_le_pow (capped : Bool) {ISk Ik ε : ℝ} (hIS : 0 ≤ ISk + ε)
    (hle : ISk + ε ≤ Ik + ε) (hpos : 0 < Ik + ε) (s₁ s₂ : ℕ) :
    1 - swWeight capped ISk Ik ε s₁ s₂ ≤ (1 - ((ISk + ε) / (Ik + ε)) ^ s₁) ^ s₂ := by
  let q := (ISk + ε) / (Ik + ε)
  have h1qs : 0 ≤ 1 - q ^ s₁ :=
    sub_nonneg.mpr (pow_le_one₀ (div_nonneg hIS hpos.le) ((div_le_one hpos).mpr hle))
  rw [swWeight_def]; cases capped
  · simp
  · simp only [↓reduceIte]; dsimp only [q] at h1qs
    simp [min_eq_left (sub_le_self (1 : ℝ) (pow_nonneg h1qs s₂))]

/-- Smooth-regime upper bound `1 - swWeight ≤ (s₁ * δ) ^ s₂` when `0 ≤ q ≤ 1` and `1 - q ≤ δ`. -/
theorem one_sub_swWeight_le_of_ratio_mem_Icc (capped : Bool) {ISk Ik ε δ : ℝ}
    (hIS : 0 ≤ ISk + ε) (hle : ISk + ε ≤ Ik + ε) (hpos : 0 < Ik + ε)
    (hδ : 1 - (ISk + ε) / (Ik + ε) ≤ δ) (s₁ s₂ : ℕ) :
    1 - swWeight capped ISk Ik ε s₁ s₂ ≤ ((s₁ : ℝ) * δ) ^ s₂ := by
  let q := (ISk + ε) / (Ik + ε)
  have hq0 : 0 ≤ q := div_nonneg hIS hpos.le; have hq1 : q ≤ 1 := (div_le_one hpos).mpr hle
  exact (one_sub_swWeight_le_pow capped hIS hle hpos s₁ s₂).trans (pow_le_pow_left₀
    (sub_nonneg.mpr (pow_le_one₀ hq0 hq1))
    ((one_sub_pow_le_mul hq0 hq1 s₁).trans (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg s₁)))
    s₂)

/-- Two-sided smooth-regime $\mathcal{O}(\delta^{s_2})$ bound on `|1 - swWeight|` for
`0 ≤ (ISk + ε) / (Ik + ε) ≤ 2` and `|(ISk + ε) / (Ik + ε) - 1| ≤ δ`. -/
theorem abs_one_sub_swWeight_le_of_abs_sub_le (capped : Bool) {ISk Ik ε δ : ℝ}
    (hq0 : 0 ≤ (ISk + ε) / (Ik + ε)) (hq2 : (ISk + ε) / (Ik + ε) ≤ 2)
    (hδ : |(ISk + ε) / (Ik + ε) - 1| ≤ δ) (s₁ s₂ : ℕ) :
    |1 - swWeight capped ISk Ik ε s₁ s₂| ≤ ((s₁ : ℝ) * 2 ^ (s₁ - 1) * δ) ^ s₂ := by
  let q := (ISk + ε) / (Ik + ε); have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  have hqpow : |1 - q ^ s₁| ≤ (s₁ : ℝ) * 2 ^ (s₁ - 1) * δ := by
    rcases eq_or_ne s₁ 0 with rfl | hs₁; · simp
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range s₁, q ^ i := Finset.sum_nonneg fun i _ ↦ pow_nonneg hq0 i
    have hsum_le : ∑ i ∈ Finset.range s₁, q ^ i ≤ (s₁ : ℝ) * 2 ^ (s₁ - 1) := by
      simpa using Finset.sum_le_card_nsmul (Finset.range s₁) _ ((2 : ℝ) ^ (s₁ - 1)) fun i hi ↦
        (pow_le_pow_left₀ hq0 hq2 i).trans
          (pow_le_pow_right₀ (by norm_num) (by rw [Finset.mem_range] at hi; omega))
    rw [abs_sub_comm, (geom_sum_mul q s₁).symm.trans (mul_comm _ _), abs_mul, abs_of_nonneg hsum0]
    linarith [mul_le_mul hδ hsum_le hsum0 hδ0]
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hqpow s₂
  rw [swWeight_def]; cases capped
  · simpa [q, abs_pow] using hpow
  · simp only [↓reduceIte]; by_cases hu : 0 ≤ (1 - q ^ s₁) ^ s₂
    · rw [min_eq_left (sub_le_self 1 hu)]; simpa [q, abs_pow] using hpow
    · rw [min_eq_right (by linarith), sub_self, abs_zero]; positivity

/-- Smooth-regime $\mathcal{O}(h^{s_2})$ rate for `swWeight` from $\mathcal{O}(h^3)$ smoothness
indicator approximations around $c h^2$ ($c > 0$, $\varepsilon \ge 0$, $3 K h \le c$). -/
theorem swWeight_smooth_rate_of_quad_bounds (capped : Bool) {ISk Ik ε c K h : ℝ}
    (hc : 0 < c) (hε : 0 ≤ ε) (hh : 0 < h) (hKh : 3 * K * h ≤ c)
    (hIS : |ISk - c * h ^ 2| ≤ K * h ^ 3) (hIk : |Ik - c * h ^ 2| ≤ K * h ^ 3) (s₁ s₂ : ℕ) :
    |1 - swWeight capped ISk Ik ε s₁ s₂| ≤
      ((s₁ : ℝ) * 2 ^ (s₁ - 1) * (3 * K / c)) ^ s₂ * h ^ s₂ := by
  have hK0 : 0 ≤ K := by nlinarith [abs_nonneg (ISk - c * h ^ 2), pow_pos hh 3]
  have hKh_sq : K * h ^ 3 ≤ (c / 3) * h ^ 2 := by nlinarith [sq_nonneg h]
  obtain ⟨hIS1, hIS2⟩ := abs_le.mp hIS; obtain ⟨hIk1, hIk2⟩ := abs_le.mp hIk
  have hc2 : 0 < (2 / 3) * c * h ^ 2 := by positivity
  have hden : 0 < Ik + ε := by linarith
  have hdiff : |(ISk + ε) / (Ik + ε) - 1| ≤ (3 * K / c) * h := by
    rw [show (ISk + ε) / (Ik + ε) - 1 = (ISk - Ik) / (Ik + ε) by field_simp [hden.ne']; ring,
      abs_div, abs_of_pos hden]
    have hnum : |ISk - Ik| ≤ 2 * K * h ^ 3 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    exact (div_le_div_of_nonneg_right hnum hden.le).trans
      ((div_le_div_of_nonneg_left (by positivity) hc2 (by linarith)).trans_eq
        (by field_simp [hc.ne', hh.ne']))
  exact (abs_one_sub_swWeight_le_of_abs_sub_le capped (div_nonneg (by linarith) hden.le)
    ((div_le_iff₀ hden).mpr (by linarith)) hdiff s₁ s₂).trans_eq
    (by rw [← mul_pow]; congr 1; ring)

/-- Discontinuous-regime upper bound `swWeight ≤ s₂ * ((ISk + ε) / (Ik + ε)) ^ s₁`. -/
theorem swWeight_le_mul_pow (capped : Bool) {ISk Ik ε : ℝ} (hIS : 0 ≤ ISk + ε)
    (hle : ISk + ε ≤ Ik + ε) (hpos : 0 < Ik + ε) (s₁ s₂ : ℕ) :
    swWeight capped ISk Ik ε s₁ s₂ ≤ (s₂ : ℝ) * ((ISk + ε) / (Ik + ε)) ^ s₁ := by
  let q := (ISk + ε) / (Ik + ε)
  have hraw : 1 - (1 - q ^ s₁) ^ s₂ ≤ (s₂ : ℝ) * q ^ s₁ := by
    simpa using one_sub_pow_le_mul (sub_nonneg.mpr (pow_le_one₀ (div_nonneg hIS hpos.le)
      ((div_le_one hpos).mpr hle))) (sub_le_self 1 (pow_nonneg (div_nonneg hIS hpos.le) s₁)) s₂
  rw [swWeight_def]; cases capped <;> [exact hraw; exact (min_le_left _ _).trans hraw]

/-- Discontinuous-stencil $\mathcal{O}(h^{2 s_1})$ rate bound for `swWeight` when
`ISk + ε ≤ C * h ^ 2` and `c₀ ≤ Ik + ε`. -/
theorem swWeight_discontinuous_rate (capped : Bool) {ISk Ik ε C c₀ h : ℝ}
    (hIS : 0 ≤ ISk + ε) (hISC : ISk + ε ≤ C * h ^ 2) (hc₀ : 0 < c₀) (hIk : c₀ ≤ Ik + ε)
    (hle : ISk + ε ≤ Ik + ε) (s₁ s₂ : ℕ) :
    swWeight capped ISk Ik ε s₁ s₂ ≤ (s₂ : ℝ) * (C / c₀) ^ s₁ * h ^ (2 * s₁) := by
  have hpos : 0 < Ik + ε := hc₀.trans_le hIk
  have hq : (ISk + ε) / (Ik + ε) ≤ C / c₀ * h ^ 2 :=
    (div_le_div_of_nonneg_right hISC hpos.le).trans
      ((div_le_div_of_nonneg_left (hIS.trans hISC) hc₀ hIk).trans_eq (by ring))
  have hpow : ((ISk + ε) / (Ik + ε)) ^ s₁ ≤ (C / c₀) ^ s₁ * h ^ (2 * s₁) :=
    (pow_le_pow_left₀ (div_nonneg hIS hpos.le) hq s₁).trans_eq (by rw [mul_pow, ← pow_mul])
  exact (swWeight_le_mul_pow capped hIS hle hpos s₁ s₂).trans
    ((mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg s₂)).trans_eq (by ring))

/-- Smooth quadratic expansion of `subSmoothInd` on a uniform grid: for any quadratic profile
`u i = a₀ + a₁ * (x i - x₀) + a₂ * (x i - x₀) ^ 2` (`1 ≤ k ≤ r`, `j + k ≤ r`, `1 ≤ r0`, `h ≤ 1`),
`subSmoothInd` equals `a₁ ^ 2 * h ^ 2 + O(h ^ 3)`. -/
theorem subSmoothInd_quad_rate {x : ℕ → ℝ} {x₀ h a₀ a₁ a₂ : ℝ} {r r0 k j : ℕ}
    (hr : 1 ≤ r) (hr0 : 1 ≤ r0) (hk1 : 1 ≤ k) (hjk : j + k ≤ r) (hh : 0 < h) (hh1 : h ≤ 1)
    (hx : ∀ i, x i = x₀ + (i : ℝ) * h) :
    |subSmoothInd x (fun i ↦ a₀ + a₁ * (x i - x₀) + a₂ * (x i - x₀) ^ 2) r r0 k j -
        a₁ ^ 2 * h ^ 2| ≤
      (4 * (r : ℝ) * |a₁| * |a₂| + (4 * (r : ℝ) ^ 2 + 4) * a₂ ^ 2) * h ^ 3 := by
  have hbound : ∀ (p q : ℝ), 0 ≤ p → 0 ≤ q → p ≤ 4 * (r : ℝ) → q ≤ 4 * (r : ℝ) ^ 2 + 4 →
      |(p * a₁ * a₂ + q * a₂ ^ 2 * h) * h ^ 3| ≤
        (4 * (r : ℝ) * |a₁| * |a₂| + (4 * (r : ℝ) ^ 2 + 4) * a₂ ^ 2) * h ^ 3 :=
      fun p q hp0 hq0 hp hq4 ↦ by
    rw [abs_mul, abs_of_pos (pow_pos hh 3)]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (pow_nonneg hh.le 3)
    have hq_le : q * a₂ ^ 2 * h ≤ (4 * (r : ℝ) ^ 2 + 4) * a₂ ^ 2 :=
      (mul_le_of_le_one_right (by positivity) hh1).trans (by nlinarith [sq_nonneg a₂])
    have habs : |p * a₁ * a₂| = p * |a₁| * |a₂| := by rw [abs_mul, abs_mul, abs_of_nonneg hp0]
    have hprod : 0 ≤ |a₁| * |a₂| := mul_nonneg (abs_nonneg a₁) (abs_nonneg a₂)
    rw [habs, abs_of_nonneg (by positivity : 0 ≤ q * a₂ ^ 2 * h)]; nlinarith
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · rw [subSmoothInd_one_uniform hr hr0 hh hx j,
      show (a₀ + a₁ * (x (j + 1) - x₀) + a₂ * (x (j + 1) - x₀) ^ 2 -
          (a₀ + a₁ * (x j - x₀) + a₂ * (x j - x₀) ^ 2)) ^ 2 - a₁ ^ 2 * h ^ 2 =
        (2 * (2 * (j : ℝ) + 1) * a₁ * a₂ + (2 * (j : ℝ) + 1) ^ 2 * a₂ ^ 2 * h) * h ^ 3 by
        rw [hx (j + 1), hx j, Nat.cast_add, Nat.cast_one]; ring]
    have hjr : (j : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hjk
    exact hbound _ _ (by positivity) (sq_nonneg _) (by nlinarith) (by nlinarith)
  · have hcongr : extrapPoly x (fun i ↦ a₀ + a₁ * (x i - x₀) + a₂ * (x i - x₀) ^ 2) j k =
        extrapPoly x (fun i ↦ (quadPoly x₀ a₀ a₁ a₂).eval (x i)) j k :=
      extrapPoly_congr fun i _ ↦ by simp [quadPoly]
    rw [subSmoothInd_def, hcongr, extrapPoly_eq_of_natDegree_le
        (injOn_Icc (strictMono_unif r hh hx) hjk) ((quadPoly_natDegree_le x₀ a₀ a₁ a₂).trans hk2),
      show x 1 - x 0 = h by rw [hx 1, hx 0]; simp, show x 0 = x₀ by rw [hx 0]; simp, hx r,
      jiangShuInd_quadPoly hr hr0]
    set c : ℝ := if 2 ≤ r0 then 4 else 0
    have hc0 : 0 ≤ c := by dsimp [c]; split_ifs <;> norm_num
    have hc4 : c ≤ 4 := by dsimp [c]; split_ifs <;> norm_num
    rw [show a₁ ^ 2 * h ^ 2 + 2 * (r : ℝ) * a₁ * a₂ * h ^ 3 +
        ((4 / 3 : ℝ) * (r : ℝ) ^ 2 + c) * a₂ ^ 2 * h ^ 4 - a₁ ^ 2 * h ^ 2 =
        (2 * (r : ℝ) * a₁ * a₂ + ((4 / 3 : ℝ) * (r : ℝ) ^ 2 + c) * a₂ ^ 2 * h) * h ^ 3 by ring]
    have hr0' : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    exact hbound _ _ (by positivity) (by positivity) (by linarith)
      (by nlinarith [sq_nonneg (r : ℝ)])

/-- Smooth quadratic expansion of `globalSmoothInd` on a uniform grid: for any quadratic profile
`u i = a₀ + a₁ * (x i - x₀) + a₂ * (x i - x₀) ^ 2` (`1 ≤ k ≤ r`, `0 < h ≤ 1`),
`globalSmoothInd` equals `a₁ ^ 2 * h ^ 2 + O(h ^ 3)`. -/
theorem globalSmoothInd_quad_rate {x : ℕ → ℝ} {x₀ h a₀ a₁ a₂ : ℝ} {r k : ℕ}
    (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hkr : k ≤ r) (hh : 0 < h) (hh1 : h ≤ 1)
    (hx : ∀ i, x i = x₀ + (i : ℝ) * h) (xStar : ℝ) :
    |globalSmoothInd x (fun i ↦ a₀ + a₁ * (x i - x₀) + a₂ * (x i - x₀) ^ 2) r xStar k -
        a₁ ^ 2 * h ^ 2| ≤
      (4 * (r : ℝ) * |a₁| * |a₂| + (4 * (r : ℝ) ^ 2 + 4) * a₂ ^ 2) * h ^ 3 := by
  have hak : greedyLeft x r xStar k + k ≤ r := by
    have := greedyLeft_le_sub (strictMono_unif r hh hx) xStar hkr; omega
  rw [globalSmoothInd_def, ← subSmoothInd_def]
  exact subSmoothInd_quad_rate hr hk1 hk1 hak hh hh1 hx

/-- Critical-point smoothness degeneracy: on $u(t) = t^2$ over the symmetric uniform grid
$x_j = (-1/2 + j)h$ ($h > 0$) with $r = 4, r_0 = 2$, `minSubSmoothInd` at $k = 1$ vanishes. -/
theorem swCriticalPoint_minSubSmoothInd_eq_zero {h : ℝ} (hh : 0 < h) :
    let x : ℕ → ℝ := fun j ↦ (-1 / 2 + (j : ℝ)) * h
    minSubSmoothInd x (fun j ↦ (x j) ^ 2) 4 2 1 = 0 := by
  intro x; have hx : ∀ j, x j = -1 / 2 * h + (j : ℝ) * h := fun j ↦ by dsimp [x]; ring
  refine le_antisymm ?_
    (minSubSmoothInd_nonneg _ 4 2 1 (by dsimp [x]; linarith) (by dsimp [x]; linarith))
  refine (minSubSmoothInd_le x (fun j ↦ (x j) ^ 2) (by decide) (j := 0) (by decide)).trans ?_
  rw [subSmoothInd_one_uniform (by decide) (by decide) hh hx 0]; dsimp [x]; ring_nf; rfl

/-- Critical-point global smoothness indicator and SW weight collapse: for $u(t) = t^2$ on
$x_j = (-1/2 + j)h$ ($h > 0$) with $r = 4, r_0 = 2, x_* = (9/2)h$, $I_1 = 36 h^4$ while
$\omega_1 = 0$ at $\varepsilon = 0$ for every $s_1 \ge 1$ and $s_2$. -/
theorem swCriticalPoint_globalSmoothInd {h : ℝ} (hh : 0 < h) {s₁ : ℕ} (hs₁ : 1 ≤ s₁) (s₂ : ℕ) :
    let x : ℕ → ℝ := fun j ↦ (-1 / 2 + (j : ℝ)) * h
    globalSmoothInd x (fun j ↦ (x j) ^ 2) 4 ((9 / 2 : ℝ) * h) 1 = 36 * h ^ 4 ∧
      swStencilWeight x (fun j ↦ (x j) ^ 2) 4 2 ((9 / 2 : ℝ) * h) 0 s₁ s₂ 1 = 0 := by
  intro x; have hx : ∀ j, x j = -1 / 2 * h + (j : ℝ) * h := fun j ↦ by dsimp [x]; ring
  have hI1 : globalSmoothInd x (fun j ↦ (x j) ^ 2) 4 ((9 / 2 : ℝ) * h) 1 = 36 * h ^ 4 := by
    rw [globalSmoothInd_def, greedyLeft_eq_sub_of_ge (strictMono_unif 4 hh hx)
      (by dsimp [x]; linarith) (by decide), ← subSmoothInd_def,
      subSmoothInd_one_uniform (by decide) le_rfl hh hx 3]; dsimp [x]; ring
  refine ⟨hI1, ?_⟩
  rw [swStencilWeight_def, ite_eq_left_iff.mpr (fun h ↦ absurd (by decide : 1 ≤ 2) h),
    swCriticalPoint_minSubSmoothInd_eq_zero hh, hI1, swWeight_def]
  simp [zero_pow (by omega : s₁ ≠ 0)]

/-- Piecewise quadratic-to-constant test function $u(t) = t^2$ for $t \le 0$ and $1$ for $t > 0$
exhibiting cross-discontinuity accuracy loss under Simple Weights. -/
noncomputable def swIssueFunc (t : ℝ) : ℝ := if t ≤ 0 then t ^ 2 else 1

theorem swIssueFunc_def (t : ℝ) : swIssueFunc t = if t ≤ 0 then t ^ 2 else 1 := by rfl

/-- Six-node uniform stencil $x_i = -1/2 + i / 5$ straddling the jump at $t = 0$. -/
noncomputable def swIssueNodes (i : ℕ) : ℝ := -1 / 2 + (1 / 5 : ℝ) * (i : ℝ)

theorem swIssueNodes_def : swIssueNodes = fun i : ℕ ↦ -1 / 2 + (1 / 5 : ℝ) * (i : ℝ) := by rfl

@[simp, grind =] theorem swIssueNodes_apply (i : ℕ) :
    swIssueNodes i = -1 / 2 + (1 / 5 : ℝ) * (i : ℝ) := by rfl

private lemma swIssueNodes_strictMono : StrictMonoOn swIssueNodes (Set.Icc 0 5) :=
  strictMono_unif (x₀ := -1 / 2) (h := 1 / 5) 5 (by norm_num) (fun j ↦ by simp; ring)

/-- Explicit nodal values `{1/4, 9/100, 1/100, 1, 1, 1}` of `swIssueFunc` on `swIssueNodes`. -/
theorem swIssue_nodal_values :
    swIssueFunc (swIssueNodes 0) = 1 / 4 ∧ swIssueFunc (swIssueNodes 1) = 9 / 100 ∧
      swIssueFunc (swIssueNodes 2) = 1 / 100 ∧ swIssueFunc (swIssueNodes 3) = 1 ∧
      swIssueFunc (swIssueNodes 4) = 1 ∧ swIssueFunc (swIssueNodes 5) = 1 := by
  simp only [swIssueFunc_def, swIssueNodes_apply]; norm_num

/-- Both reference substencil smoothness indicators `IS_1` and `IS_2` vanish on `swIssueNodes`. -/
theorem swIssue_minSubSmoothInd_eq_zero :
    minSubSmoothInd swIssueNodes (fun i ↦ swIssueFunc (swIssueNodes i)) 5 2 1 = 0 ∧
      minSubSmoothInd swIssueNodes (fun i ↦ swIssueFunc (swIssueNodes i)) 5 2 2 = 0 := by
  have hconst : ∀ {k : ℕ} (_ : k ≤ 2),
      minSubSmoothInd swIssueNodes (fun i ↦ swIssueFunc (swIssueNodes i)) 5 2 k = 0 := fun hk ↦ by
    refine le_antisymm
      ((minSubSmoothInd_le swIssueNodes _ (by omega) (j := 3) (by omega)).trans ?_)
      (minSubSmoothInd_nonneg _ 5 2 _ (by norm_num) (by norm_num))
    rw [subSmoothInd_def,
      extrapPoly_const (c := 1) (injOn_Icc swIssueNodes_strictMono (by omega)), jiangShuInd_const]
    intro j hj; have := Finset.mem_Icc.mp hj
    rcases (by omega : j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl <;>
      simp [swIssueFunc_def] <;> norm_num
  exact ⟨hconst (by decide), hconst le_rfl⟩

/-- All five Simple Weights vanish at `ε = 0` on `swIssueNodes` for any `s₁ ≥ 1` and `s₂`. -/
theorem swIssue_weights_eq_zero {s₁ k : ℕ} (hs₁ : 1 ≤ s₁) (s₂ : ℕ) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    swStencilWeight swIssueNodes (fun i ↦ swIssueFunc (swIssueNodes i))
      5 2 (-7 / 10) 0 s₁ s₂ k = 0 := by
  obtain ⟨hIS1, hIS2⟩ := swIssue_minSubSmoothInd_eq_zero; rw [swStencilWeight_def]; split_ifs
  · have : minSubSmoothInd swIssueNodes (fun i ↦ swIssueFunc (swIssueNodes i)) 5 2 k = 0 := by
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> assumption
    rw [this, swWeight_def]; simp [zero_pow (by omega : s₁ ≠ 0)]
  · rw [hIS2, swWeight_def]; simp [zero_pow (by omega : s₁ ≠ 0)]

/-- Suboptimality of Simple Weights across a jump: at `xStar = -7 / 10` (`ε = 0`, `s₁ ≥ 1`), SW
weighted extrapolation collapses to `1 / 4 = u_0`, whereas quadratic extrapolation on `{0, 1, 2}`
recovers `49 / 100 = swIssueFunc (-7 / 10)`. -/
theorem swIssue_weightedExtrap_suboptimal {s₁ : ℕ} (hs₁ : 1 ≤ s₁) (s₂ : ℕ) :
    let u : ℕ → ℝ := fun i ↦ swIssueFunc (swIssueNodes i)
    weightedExtrap swIssueNodes u 5 (-7 / 10)
        (swStencilWeight swIssueNodes u 5 2 (-7 / 10) 0 s₁ s₂) = 1 / 4 ∧
      (extrapPoly swIssueNodes u 0 2).eval (-7 / 10) = 49 / 100 ∧
      swIssueFunc (-7 / 10) = 49 / 100 := by
  intro u
  have hzero_rec : ∀ (p ω : ℕ → ℝ) (m : ℕ),
      (∀ k ∈ Finset.Icc 1 m, ω k = 0) → weightedExtrapRec p ω m = p 0 := fun p ω m hw ↦ by
    induction m with | zero => simp | succ m ih =>
      rw [weightedExtrapRec_succ, hw (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩),
        ih fun k hk ↦ hw k (Finset.mem_Icc.mpr
          ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)]; ring
  refine ⟨?_, ?_, by simp [swIssueFunc_def]; norm_num⟩
  · rw [weightedExtrap_def, hzero_rec _ _ 5 (fun k hk ↦ swIssue_weights_eq_zero hs₁ s₂
      (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2),
      greedyLeft_eq_zero_of_le swIssueNodes_strictMono (by norm_num) (by decide),
      extrapPoly_zero, Polynomial.eval_C]; exact swIssue_nodal_values.1
  · have hcongr : extrapPoly swIssueNodes u 0 2 = extrapPoly swIssueNodes
        (fun j ↦ (Polynomial.X ^ 2 : ℝ[X]).eval (swIssueNodes j)) 0 2 :=
      extrapPoly_congr fun j hj ↦ by
        have := Finset.mem_Icc.mp hj
        rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
          simp [u, swIssueFunc_def] <;> norm_num
    rw [hcongr, extrapPoly_eq_of_natDegree_le
      (injOn_Icc swIssueNodes_strictMono (by decide)) (by simp)]; norm_num

end SimpleWeights

section ImprovedWeights

private lemma sq_eval_sub_le_mul_integral_deriv_sq (p : ℝ[X]) {a b : ℝ} (hab : a ≤ b) :
    (p.eval b - p.eval a) ^ 2 ≤ (b - a) * ∫ t in a..b, (p.derivative.eval t) ^ 2 := by
  rcases eq_or_lt_of_le hab with rfl | hlt; · simp
  have hh : 0 < b - a := sub_pos.mpr hlt; let c : ℝ := (p.eval b - p.eval a) / (b - a)
  have hnonneg : 0 ≤ ∫ t in a..b, (p.derivative.eval t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hint1 : IntervalIntegrable (fun t ↦ (p.derivative.eval t) ^ 2) MeasureTheory.volume a b :=
    (p.derivative.continuous.pow 2).intervalIntegrable a b
  have hint2 : IntervalIntegrable (fun t ↦ p.derivative.eval t) MeasureTheory.volume a b :=
    p.derivative.continuous.intervalIntegrable a b
  have hint3 : IntervalIntegrable (fun _ : ℝ ↦ c ^ 2) MeasureTheory.volume a b :=
    continuous_const.intervalIntegrable a b
  rw [show (fun t ↦ (p.derivative.eval t - c) ^ 2) = fun t ↦
      (p.derivative.eval t) ^ 2 - (2 * c * p.derivative.eval t - c ^ 2) by ext t; ring,
    intervalIntegral.integral_sub hint1 ((hint2.const_mul (2 * c)).sub hint3),
    intervalIntegral.integral_sub (hint2.const_mul (2 * c)) hint3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ p.hasDerivAt t) hint2] at hnonneg
  have hmul := mul_nonneg hh.le hnonneg
  have hcalc : (b - a) * ((∫ t in a..b, (p.derivative.eval t) ^ 2) -
      (2 * c * (p.eval b - p.eval a) - (b - a) * c ^ 2)) =
      (b - a) * (∫ t in a..b, (p.derivative.eval t) ^ 2) - (p.eval b - p.eval a) ^ 2 := by
    dsimp [c]; field_simp [hh.ne']; ring
  linarith

private lemma sum_sq_diff_le_jiangShuInd {x u : ℕ → ℝ} {x₀ h : ℝ} {r j k : ℕ}
    (hk1 : 1 ≤ k) (hjk : j + k ≤ r) (hh : 0 < h) (hx : ∀ i, x i = x₀ + (i : ℝ) * h) :
    (1 / (k : ℝ)) * ∑ s ∈ Finset.range k, (u (j + s + 1) - u (j + s)) ^ 2 ≤
      jiangShuInd k (x j) (x (j + k)) h (extrapPoly x u j k) k := by
  let p := extrapPoly x u j k; have hinj := injOn_Icc (strictMono_unif r hh hx) hjk
  have hxj : x j ≤ x (j + k) :=
    (strictMono_unif r hh hx).monotoneOn ⟨Nat.zero_le j, by omega⟩ ⟨Nat.zero_le _, hjk⟩ (by omega)
  have hadj : ∀ n : ℕ, ∫ t in x j..x (j + n), h * (p.derivative.eval t) ^ 2 =
      ∑ s ∈ Finset.range n, ∫ t in x (j + s)..x (j + s + 1), h * (p.derivative.eval t) ^ 2 := by
    intro n; induction n with | zero => simp | succ n ih =>
      have hf : Continuous (fun t ↦ h * (p.derivative.eval t) ^ 2) :=
        continuous_const.mul (p.derivative.continuous.pow 2)
      rw [Finset.sum_range_succ, ← ih, show j + (n + 1) = j + n + 1 by omega,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hf.intervalIntegrable (μ := MeasureTheory.volume) (x j) (x (j + n)))
          (hf.intervalIntegrable (μ := MeasureTheory.volume) (x (j + n)) (x (j + n + 1)))]
  rw [jiangShuInd_def]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun ℓ ↦
      ∫ t in x j..x (j + k), h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] p).eval t) ^ 2)
    (fun ℓ _ ↦ intervalIntegral.integral_nonneg hxj fun _ _ ↦ by positivity)
    (Finset.mem_Icc.mpr ⟨le_rfl, hk1⟩))
  simp only [Nat.reduceMul, Nat.add_one_sub_one, pow_one, Function.iterate_one]; rw [hadj k]
  refine Finset.sum_le_sum fun s hs ↦ ?_; have hs' : s < k := Finset.mem_range.mp hs
  have hev1 : p.eval (x (j + s)) = u (j + s) :=
    eval_extrapPoly_node hinj (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hev2 : p.eval (x (j + s + 1)) = u (j + s + 1) :=
    eval_extrapPoly_node hinj (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hstep : x (j + s + 1) - x (j + s) = h := by
    rw [hx (j + s + 1), hx (j + s), Nat.cast_add, Nat.cast_one]; ring
  rw [intervalIntegral.integral_const_mul, ← hstep, ← hev1, ← hev2]
  exact sq_eval_sub_le_mul_integral_deriv_sq p (by linarith)

private lemma globalSmoothInd_two_left {x u : ℕ → ℝ} {h : ℝ} {r : ℕ} (hr : 2 ≤ r) (hh : 0 < h)
    (hx : ∀ j, x j = (j : ℝ) * h) (hu0 : u 0 = 0) (hu1 : u 1 = 1) :
    globalSmoothInd x u r (-h) 2 = ((4 - u 2) / 2) ^ 2 + (r : ℝ) * (4 - u 2) * (u 2 - 2) / 2 +
      ((4 / 3 : ℝ) * (r : ℝ) ^ 2 + 4) * ((u 2 - 2) / 2) ^ 2 := by
  have hx0 : ∀ j, x j = 0 + (j : ℝ) * h := fun j ↦ by simp [hx j]
  have hmono : StrictMonoOn x (Set.Icc 0 r) := strictMono_unif r hh hx0
  let Q := quadPoly 0 0 ((4 - u 2) / (2 * h)) ((u 2 - 2) / (2 * h ^ 2))
  have hcongr : extrapPoly x u 0 2 = extrapPoly x (fun j ↦ Q.eval (x j)) 0 2 :=
    extrapPoly_congr fun j hj ↦ by
      have := Finset.mem_Icc.mp hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;>
        simp [Q, quadPoly, hx, hu0, hu1] <;> field_simp [hh.ne'] <;> ring
  rw [globalSmoothInd_def, greedyLeft_eq_zero_of_le hmono (by rw [hx 0]; simp; linarith) hr,
    hcongr, extrapPoly_eq_of_natDegree_le (injOn_Icc hmono (by omega))
      (quadPoly_natDegree_le _ _ _ _),
    show x 1 - x 0 = h by rw [hx 1, hx 0]; simp, show x 0 = 0 by rw [hx 0]; simp, hx0 r,
    jiangShuInd_quadPoly (by omega) (by decide)]
  simp only [Nat.le_refl, ↓reduceIte]; field_simp [hh.ne']

/-- Nodal data `u_0 = 0, u_1 = 1, u_j = j - 2/5` (`j ≥ 2`) witnessing `I_1 / I_2 = 15 / 8 > 1`. -/
noncomputable def alphaLiteralCounterData (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then 1 else (j : ℝ) - 2 / 5

theorem alphaLiteralCounterData_def : alphaLiteralCounterData =
    fun j : ℕ ↦ if j = 0 then 0 else if j = 1 then 1 else (j : ℝ) - 2 / 5 := by rfl

@[simp, grind =] theorem alphaLiteralCounterData_apply (j : ℕ) : alphaLiteralCounterData j =
    if j = 0 then 0 else if j = 1 then 1 else (j : ℝ) - 2 / 5 := by rfl

/-- On every uniform grid `x j = j * h` (`h > 0`) with `r = 4, k = 2, xStar = -h`, the literal
ratio `globalSmoothInd ... 1 / globalSmoothInd ... 2` equals `15 / 8 > 1`. -/
theorem globalSmoothInd_one_div_two_gt_one {x : ℕ → ℝ} {h : ℝ} (hh : 0 < h)
    (hx : ∀ j, x j = (j : ℝ) * h) :
    globalSmoothInd x alphaLiteralCounterData 4 (-h) 1 = 1 ∧
      globalSmoothInd x alphaLiteralCounterData 4 (-h) 2 = 8 / 15 ∧
      globalSmoothInd x alphaLiteralCounterData 4 (-h) 1 /
        globalSmoothInd x alphaLiteralCounterData 4 (-h) 2 = 15 / 8 := by
  have hx0 : ∀ j, x j = 0 + (j : ℝ) * h := fun j ↦ by simp [hx j]
  have hI1 : globalSmoothInd x alphaLiteralCounterData 4 (-h) 1 = 1 := by
    rw [globalSmoothInd_def, greedyLeft_eq_zero_of_le (strictMono_unif 4 hh hx0)
      (by rw [hx 0]; simp; linarith) (by decide), ← subSmoothInd_def,
      subSmoothInd_one_uniform (by decide) le_rfl hh hx0 0]; norm_num
  have hI2 : globalSmoothInd x alphaLiteralCounterData 4 (-h) 2 = 8 / 15 := by
    rw [globalSmoothInd_two_left (by decide) hh hx (by simp) (by simp)]; norm_num
  exact ⟨hI1, hI2, by rw [hI1, hI2]; norm_num⟩

/-- Nodal data `u_0 = 0, u_1 = 1, u_j = j - 2/7` (`j ≥ 2`) witnessing `IS_1 / I_2 = 5 / 4 > 1`. -/
noncomputable def alphaMinSubCounterData (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j = 1 then 1 else (j : ℝ) - 2 / 7

theorem alphaMinSubCounterData_def : alphaMinSubCounterData =
    fun j : ℕ ↦ if j = 0 then 0 else if j = 1 then 1 else (j : ℝ) - 2 / 7 := by rfl

@[simp, grind =] theorem alphaMinSubCounterData_apply (j : ℕ) : alphaMinSubCounterData j =
    if j = 0 then 0 else if j = 1 then 1 else (j : ℝ) - 2 / 7 := by rfl

/-- On every uniform grid `x j = j * h` (`h > 0`) with `r = 6, k = 2, xStar = -h`, the minimum
substencil ratio `minSubSmoothInd ... 6 1 1 / globalSmoothInd ... 6 (-h) 2` equals `5 / 4 > 1`. -/
theorem minSubSmoothInd_one_div_two_gt_one {x : ℕ → ℝ} {h : ℝ} (hh : 0 < h)
    (hx : ∀ j, x j = (j : ℝ) * h) :
    minSubSmoothInd x alphaMinSubCounterData 6 1 1 = 25 / 49 ∧
      globalSmoothInd x alphaMinSubCounterData 6 (-h) 2 = 20 / 49 ∧
      minSubSmoothInd x alphaMinSubCounterData 6 1 1 /
        globalSmoothInd x alphaMinSubCounterData 6 (-h) 2 = 5 / 4 := by
  have hx0 : ∀ j, x j = 0 + (j : ℝ) * h := fun j ↦ by simp [hx j]
  have hIS1 : minSubSmoothInd x alphaMinSubCounterData 6 1 1 = 25 / 49 := by
    refine le_antisymm ?_ (le_minSubSmoothInd (by decide) fun j hj ↦ ?_)
    · refine (minSubSmoothInd_le x alphaMinSubCounterData
        (by decide) (j := 1) (by decide)).trans ?_
      rw [subSmoothInd_one_uniform (by decide) le_rfl hh hx0 1]; norm_num
    · rw [subSmoothInd_one_uniform (by decide) le_rfl hh hx0 j]
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hI2 : globalSmoothInd x alphaMinSubCounterData 6 (-h) 2 = 20 / 49 := by
    rw [globalSmoothInd_two_left (by decide) hh hx (by simp) (by simp)]; norm_num
  exact ⟨hIS1, hI2, by rw [hIS1, hI2]; norm_num⟩

/-- On any uniform grid (`0 < h`, `1 ≤ r`), `minSubSmoothInd x u r 1 1` equals
$\min_{0 \le j \le r - 1} (u_{j+1} - u_j)^2$. -/
theorem minSubSmoothInd_one_eq_min_sq_diff {x : ℕ → ℝ} (u : ℕ → ℝ) {x₀ h : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hh : 0 < h) (hx : ∀ j, x j = x₀ + (j : ℝ) * h) :
    minSubSmoothInd x u r 1 1 =
      (Finset.Icc 0 (r - 1)).inf' ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
        (fun j ↦ (u (j + 1) - u j) ^ 2) := by
  rw [minSubSmoothInd_def]; split_ifs
  exact Finset.inf'_congr _ rfl fun j _ ↦ subSmoothInd_one_uniform hr le_rfl hh hx j

private lemma minSubSmoothInd_one_le_avg_range {x : ℕ → ℝ} (u : ℕ → ℝ) {x₀ h : ℝ} {r j k : ℕ}
    (hk1 : 1 ≤ k) (hjk : j + k ≤ r) (hh : 0 < h) (hx : ∀ i, x i = x₀ + (i : ℝ) * h) :
    minSubSmoothInd x u r 1 1 ≤
      (1 / (k : ℝ)) * ∑ s ∈ Finset.range k, (u (j + s + 1) - u (j + s)) ^ 2 := by
  have hr : 1 ≤ r := hk1.trans (Nat.le_trans (Nat.le_add_left k j) hjk)
  have hsum : ∑ _ ∈ Finset.range k, minSubSmoothInd x u r 1 1 ≤
      ∑ s ∈ Finset.range k, (u (j + s + 1) - u (j + s)) ^ 2 :=
    Finset.sum_le_sum fun s hs ↦ by
      have hs' := Finset.mem_range.mp hs
      rw [← subSmoothInd_one_uniform hr le_rfl hh hx (j + s)]
      exact minSubSmoothInd_le x u hr (by omega)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  exact (le_div_iff₀' (Nat.cast_pos.mpr hk1)).mpr hsum |>.trans_eq (by ring)

/-- Cauchy–Schwarz inequality chain on uniform grids (`0 < h`, `1 ≤ r`):
`0 ≤ IS_1 ≤ (1 / r) * ∑_{i=1}^r (u_i - u_{i-1})^2 ≤ I_r`. -/
theorem minSubSmoothInd_one_le_globalSmoothInd_top {x : ℕ → ℝ} (u : ℕ → ℝ) {x₀ h : ℝ} {r : ℕ}
    (hr : 1 ≤ r) (hh : 0 < h) (hx : ∀ j, x j = x₀ + (j : ℝ) * h) (xStar : ℝ) :
    0 ≤ minSubSmoothInd x u r 1 1 ∧
      minSubSmoothInd x u r 1 1 ≤
        (1 / (r : ℝ)) * ∑ i ∈ Finset.Icc 1 r, (u i - u (i - 1)) ^ 2 ∧
      (1 / (r : ℝ)) * ∑ i ∈ Finset.Icc 1 r, (u i - u (i - 1)) ^ 2 ≤
        globalSmoothInd x u r xStar r := by
  have hreindex : ∑ i ∈ Finset.Icc 1 r, (u i - u (i - 1)) ^ 2 =
      ∑ s ∈ Finset.range r, (u (0 + s + 1) - u (0 + s)) ^ 2 := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [Nat.add_comm 1 s]
  refine ⟨minSubSmoothInd_nonneg u r 1 1
      (by rw [hx 0, hx r]; simp [mul_nonneg (Nat.cast_nonneg r) hh.le])
      (by rw [hx 0, hx 1]; simp; linarith),
    hreindex ▸ minSubSmoothInd_one_le_avg_range u hr (by omega) hh hx, ?_⟩
  rw [hreindex, globalSmoothInd_def, greedyLeft_top, show x 1 - x 0 = h by rw [hx 1, hx 0]; simp]
  simpa using sum_sq_diff_le_jiangShuInd (r := r) hr (by omega) hh hx (j := 0)

/-- Unit-interval membership `minSubSmoothInd x u r 1 1 / globalSmoothInd x u r xStar r ∈ [0, 1]`
at `k = r` whenever `0 < globalSmoothInd x u r xStar r`. -/
theorem minSubSmoothInd_one_div_globalSmoothInd_top_mem {x : ℕ → ℝ} (u : ℕ → ℝ) {x₀ h : ℝ}
    {r : ℕ} (hr : 1 ≤ r) (hh : 0 < h) (hx : ∀ j, x j = x₀ + (j : ℝ) * h) (xStar : ℝ)
    (hIr : 0 < globalSmoothInd x u r xStar r) :
    minSubSmoothInd x u r 1 1 / globalSmoothInd x u r xStar r ∈ Set.Icc 0 1 := by
  obtain ⟨h0, h1, h2⟩ := minSubSmoothInd_one_le_globalSmoothInd_top u hr hh hx xStar
  exact ⟨div_nonneg h0 hIr.le, (div_le_one hIr).mpr (h1.trans h2)⟩

/-- All-`k` local-interval Cauchy–Schwarz bound: for every `1 ≤ k ≤ r` on a uniform grid,
`minSubSmoothInd x u r 1 1` never exceeds `jiangShuInd` of `p_k` on `[x_{i_k}, x_{i_k + k}]`. -/
theorem minSubSmoothInd_one_le_local_jiangShuInd {x : ℕ → ℝ} (u : ℕ → ℝ) {x₀ h : ℝ} {r k : ℕ}
    (hk1 : 1 ≤ k) (hkr : k ≤ r) (hh : 0 < h) (hx : ∀ j, x j = x₀ + (j : ℝ) * h) (xStar : ℝ) :
    minSubSmoothInd x u r 1 1 ≤
      jiangShuInd k (x (greedyLeft x r xStar k)) (x (greedyLeft x r xStar k + k)) h
        (extrapPoly x u (greedyLeft x r xStar k) k) k := by
  have hik : greedyLeft x r xStar k + k ≤ r := by
    have := greedyLeft_le_sub (strictMono_unif r hh hx) xStar hkr; omega
  exact (minSubSmoothInd_one_le_avg_range u hk1 hik hh hx).trans
    (sum_sq_diff_le_jiangShuInd hk1 hik hh hx)

/-- Exact identity `1 - iwWeight ρ = ρ / (1 + ρ)` whenever `1 + ρ ≠ 0`. -/
theorem one_sub_iwWeight_eq {ρ : ℝ} (hρ : 1 + ρ ≠ 0) : 1 - iwWeight ρ = ρ / (1 + ρ) := by
  rw [iwWeight_def]; field_simp [hρ]; ring

/-- Smooth-regime Improved Weights bound `1 - iwWeight ρ ≤ ρ` for `0 ≤ ρ`. -/
theorem one_sub_iwWeight_le {ρ : ℝ} (hρ : 0 ≤ ρ) : 1 - iwWeight ρ ≤ ρ := by
  rw [one_sub_iwWeight_eq (by linarith)]; exact div_le_self hρ (le_add_of_nonneg_right hρ)

/-- Discontinuous-regime Improved Weights bound `iwWeight ρ ≤ 1 / ρ` for `0 < ρ`. -/
theorem iwWeight_le_inv {ρ : ℝ} (hρ : 0 < ρ) : iwWeight ρ ≤ 1 / ρ := by
  rw [iwWeight_def]; exact one_div_le_one_div_of_le hρ (by linarith)

private lemma inf'_mul_nonneg {α : Type*} {s : Finset α} (hs : s.Nonempty) {c : ℝ}
    (hc : 0 ≤ c) (f : α → ℝ) : s.inf' hs (fun j ↦ c * f j) = c * s.inf' hs f := by
  refine le_antisymm ?_
    (Finset.le_inf' hs _ fun j hj ↦ mul_le_mul_of_nonneg_left (Finset.inf'_le f hj) hc)
  obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hs f; rw [hjeq]; exact Finset.inf'_le _ hj

private lemma globalSmoothInd_smul (x u : ℕ → ℝ) (μ : ℝ) (r : ℕ) (xStar : ℝ) (k : ℕ) :
    globalSmoothInd x (fun j ↦ μ * u j) r xStar k = μ ^ 2 * globalSmoothInd x u r xStar k := by
  rw [globalSmoothInd_def, globalSmoothInd_def, extrapPoly_smul, jiangShuInd_smul]

private lemma minSubSmoothInd_smul (x u : ℕ → ℝ) (μ : ℝ) (r r0 k : ℕ) :
    minSubSmoothInd x (fun j ↦ μ * u j) r r0 k = μ ^ 2 * minSubSmoothInd x u r r0 k := by
  rw [minSubSmoothInd_def, minSubSmoothInd_def]; split_ifs with hkr
  · have hne : (Finset.Icc 0 (r - k)).Nonempty := Finset.nonempty_Icc.mpr (Nat.zero_le _)
    have hcongr := Finset.inf'_congr hne rfl (fun j _ ↦ by
        rw [subSmoothInd_def, subSmoothInd_def, extrapPoly_smul, jiangShuInd_smul] :
      ∀ j ∈ Finset.Icc 0 (r - k),
        subSmoothInd x (fun i ↦ μ * u i) r r0 k j = μ ^ 2 * subSmoothInd x u r r0 k j)
    rw [hcongr, inf'_mul_nonneg hne (sq_nonneg μ)]
  · simp

/-- Scaling law `tvBeta1D (fun j ↦ μ * u j) n r0 = (μ ^ 2) ^ r0 * tvBeta1D u n r0`. -/
theorem tvBeta1D_smul (u : ℕ → ℝ) (μ : ℝ) (n r0 : ℕ) :
    tvBeta1D (fun j ↦ μ * u j) n r0 = (μ ^ 2) ^ r0 * tvBeta1D u n r0 := by
  rw [tvBeta1D_def, tvBeta1D_def, tvStepAvg1D_smul, mul_pow, pow_mul, sq_abs]

/-- Exact scale invariance of the TV-regularized Improved Weights ratio `iwSigmaBeta` at `r0 = 1`
under data rescaling `u ↦ fun j ↦ μ * u j` (`μ ≠ 0`). -/
theorem iwSigmaBeta_smul_invariant_one (x u : ℕ → ℝ) {μ : ℝ} (hμ : μ ≠ 0) (κ : ℝ)
    (r n k : ℕ) (xStar : ℝ) :
    iwSigmaBeta (minSubSmoothInd x (fun j ↦ μ * u j) r 1 k)
        (globalSmoothInd x (fun j ↦ μ * u j) r xStar k) (κ * tvBeta1D (fun j ↦ μ * u j) n 1) =
      iwSigmaBeta (minSubSmoothInd x u r 1 k) (globalSmoothInd x u r xStar k)
        (κ * tvBeta1D u n 1) := by
  rw [iwSigmaBeta_def, iwSigmaBeta_def, minSubSmoothInd_smul, globalSmoothInd_smul, tvBeta1D_smul,
    pow_one, show (μ ^ 2 * minSubSmoothInd x u r 1 k + κ * (μ ^ 2 * tvBeta1D u n 1)) /
        (μ ^ 2 * globalSmoothInd x u r xStar k + κ * (μ ^ 2 * tvBeta1D u n 1)) =
      (μ ^ 2 * (minSubSmoothInd x u r 1 k + κ * tvBeta1D u n 1)) /
        (μ ^ 2 * (globalSmoothInd x u r xStar k + κ * tvBeta1D u n 1)) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hμ)]

/-- Exact scale invariance of `iwSigmaBeta` for arbitrary `r0` under parameterized regularization
`β = (μ * lam) ^ 2 * h ^ (2 * r0)` when `u ↦ fun j ↦ μ * u j` (`μ ≠ 0`). -/
theorem iwSigmaBeta_param_smul_invariant (x u : ℕ → ℝ) {μ : ℝ} (hμ : μ ≠ 0) (lam h : ℝ)
    (r r0 k : ℕ) (xStar : ℝ) :
    iwSigmaBeta (minSubSmoothInd x (fun j ↦ μ * u j) r r0 k)
        (globalSmoothInd x (fun j ↦ μ * u j) r xStar k) ((μ * lam) ^ 2 * h ^ (2 * r0)) =
      iwSigmaBeta (minSubSmoothInd x u r r0 k) (globalSmoothInd x u r xStar k)
        (lam ^ 2 * h ^ (2 * r0)) := by
  rw [iwSigmaBeta_def, iwSigmaBeta_def, minSubSmoothInd_smul, globalSmoothInd_smul,
    show (μ ^ 2 * minSubSmoothInd x u r r0 k + (μ * lam) ^ 2 * h ^ (2 * r0)) /
        (μ ^ 2 * globalSmoothInd x u r xStar k + (μ * lam) ^ 2 * h ^ (2 * r0)) =
      (μ ^ 2 * (minSubSmoothInd x u r r0 k + lam ^ 2 * h ^ (2 * r0))) /
        (μ ^ 2 * (globalSmoothInd x u r xStar k + lam ^ 2 * h ^ (2 * r0))) by ring,
    mul_div_mul_left _ _ (pow_ne_zero 2 hμ)]

/-- $\mathcal{O}(h^{2 r_0})$ upper bound on `tvBeta1D` for Lipschitz profiles on uniform grids. -/
theorem tvBeta1D_le_pow_lipschitz {f : ℝ → ℝ} {L x₀ h : ℝ} {n r0 : ℕ}
    (hf : ∀ y z, |f y - f z| ≤ L * |y - z|) (hh : 0 ≤ h) (hn : 1 ≤ n) :
    tvBeta1D (fun j ↦ f (x₀ + (j : ℝ) * h)) n r0 ≤ (L * h) ^ (2 * r0) := by
  rw [tvBeta1D_def]
  refine pow_le_pow_left₀ (tvStepAvg1D_nonneg _ n) ?_ (2 * r0)
  rw [tvStepAvg1D_def]
  have hsum := Finset.sum_le_sum fun j (hj : j ∈ Finset.Icc 1 n) ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hdiff : |(x₀ + (j : ℝ) * h) - (x₀ + ((j - 1 : ℕ) : ℝ) * h)| = h := by
      rw [Nat.cast_sub hj1, Nat.cast_one,
        show (x₀ + (j : ℝ) * h) - (x₀ + ((j : ℝ) - 1) * h) = h by ring, abs_of_nonneg hh]
    exact (hf _ _).trans_eq (by rw [hdiff])
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] at hsum
  rw [one_div_mul_eq_div, div_le_iff₀ (Nat.cast_pos.mpr hn)]; linarith

end ImprovedWeights

end Papers.arxiv_2501_17106
