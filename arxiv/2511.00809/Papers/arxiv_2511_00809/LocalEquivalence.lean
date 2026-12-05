module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han, "An
   Elementary Approach to MacWilliams Extension Property and Constant Weight Code with Respect
   to Weighted Hamming Metric", arXiv:2511.00809 (v1), https://arxiv.org/abs/2511.00809.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Papers.arxiv_2511_00809.Defs

import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Subspace Weight Identities and Local Equivalence (`arXiv:2511.00809v1`, Section 2.2 & Section 3)

This module formalizes the $q$-binomial preliminaries, Proposition 2.1, and Theorem 2.1 (together
with their Section 3 double-counting and duality proofs) from Yang Xu, Haibin Kan, and Guangyue
Han, *"An Elementary Approach to MacWilliams Extension Property and Constant Weight Code with
Respect to Weighted Hamming Metric"* (`arXiv:2511.00809v1`):

1. **$q$-binomial coefficients and subspace interval counting (Section 2.2, p. 3)**:
   * `qBinom_cast_real_eq_ite_prod`: product formula for the Gaussian $q$-binomial coefficient
     $\begin{bmatrix} n \\ r \end{bmatrix}_q$ over $\mathbb{R}$.
   * `card_subspaces_containing_eq_qBinom`: the number of $b$-dimensional $\mathbb{F}$-subspaces of
     $X$ containing an $a$-dimensional subspace $A \le X$ ($a \le b$) equals
     $\begin{bmatrix} k - a \\ b - a \end{bmatrix}_q$.
2. **Proposition 2.1 (Equations 2.7 and 2.8, proved in Section 3, p. 4–5)**:
   * `sum_wt_subspace_eq`, `sum_wt_subspace_eq_zpow`, `sum_wt_subspace_eq_card_mul`:
     $\sum_{\theta \in B} \mathrm{wt}(f(\theta)) = (q^m - q^{m-1}) \mathrm{Wt}(f[B])$ for an
     $m$-dimensional subspace $B \le_{\mathbb{F}} X$.
   * `sum_subspaceWt_containing_eq`:
     $\sum_{B \le X,\ \dim B = m,\ A \le B} \mathrm{Wt}(f[B]) =
     q^{k-m} \begin{bmatrix} k-a-1 \\ m-a-1 \end{bmatrix}_q \mathrm{Wt}(f[X]) +
     \begin{bmatrix} k-a-1 \\ m-a \end{bmatrix}_q \mathrm{Wt}(f[A])$.
3. **Theorem 2.1 (Equation 2.9 and Equations 3.1–3.2, proved in Section 3, p. 5)**:
   * `LocallyEquivalent.subspaceWt_map_eq` and `locallyEquivalent_of_subspaceWt_map_eq`:
     necessary and sufficient subspace-weight conditions for local $\omega$-equivalence
     (Theorem 2.1(1)).
   * `subspaceWt_map_basis_subspace_eq` (Equations 3.1–3.2) and
     `locallyEquivalent_iff_sum_colMap_mem_line_eq` (Theorem 2.1(2), Equation 2.9):
     matrix-column characterization of local $\omega$-equivalence across $1$-dimensional subspaces
     $I \le_{\mathbb{F}} \mathbb{F}^{[k]}$.
-/

public section

namespace Papers.arxiv_2511_00809

open Finset Function Matrix Submodule TauCeti

/-! ### $q$-binomial coefficient product identity and subspace interval counting -/

section QBinomialPreliminaries

private theorem natCast_qBinom (q n r : ℕ) :
    ((qBinom q n r : ℕ) : ℝ) = qBinom (q : ℝ) n r :=
  RingHom.map_qBinom (Nat.castRingHom ℝ) q n r

/-- Product formula for the Gaussian $q$-binomial coefficient (Section 2.2, p. 3): for an integer
$q \ge 2$ and $(n, r) \in \mathbb{N}^2$,
$$\begin{bmatrix} n \\ r \end{bmatrix}_q = \begin{cases}
0, & n + 1 \le r, \\
\prod_{i=1}^r \frac{q^{i+n-r} - 1}{q^i - 1}, & n \ge r.
\end{cases}$$ -/
theorem qBinom_cast_real_eq_ite_prod {q : ℕ} (hq : 2 ≤ q) (n r : ℕ) :
    qBinom (q : ℝ) n r =
      if n + 1 ≤ r then 0
      else ∏ i ∈ Finset.range r,
        (((q : ℝ) ^ (i + 1 + n - r) - 1) / ((q : ℝ) ^ (i + 1) - 1)) := by
  split_ifs with hnr
  · exact qBinom_eq_zero_of_lt (q : ℝ) hnr
  · have hle : r ≤ n := by omega
    induction r with
    | zero => simp
    | succ r ih =>
      have hrn : r ≤ n := Nat.le_of_succ_le hle
      have hstep_real := qBinom_mul_pow_sub_one_ring (q : ℝ) n r
      have hden_pos : (0 : ℝ) < (q : ℝ) ^ (r + 1) - 1 := by
        have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
        have hpow : (1 : ℝ) < (q : ℝ) ^ (r + 1) := one_lt_pow₀ hq1 (Nat.succ_ne_zero r)
        linarith
      have hqbinom_div :
          qBinom (q : ℝ) n (r + 1) =
            qBinom (q : ℝ) n r * (((q : ℝ) ^ (n - r) - 1) / ((q : ℝ) ^ (r + 1) - 1)) := by
        rw [mul_div_assoc', eq_div_iff (ne_of_gt hden_pos)]
        exact hstep_real
      rw [hqbinom_div, ih (by omega) hrn, Finset.prod_div_distrib, Finset.prod_div_distrib,
        div_mul_div_comm, Finset.prod_range_succ' (fun i ↦ (q : ℝ) ^ (i + 1 + n - (r + 1)) - 1),
        Finset.prod_range_succ (fun i ↦ (q : ℝ) ^ (i + 1) - 1)]
      have hnum :
          (∏ k ∈ Finset.range r, ((q : ℝ) ^ (k + 1 + 1 + n - (r + 1)) - 1)) *
              ((q : ℝ) ^ (0 + 1 + n - (r + 1)) - 1) =
            (∏ x ∈ Finset.range r, ((q : ℝ) ^ (x + 1 + n - r) - 1)) *
              ((q : ℝ) ^ (n - r) - 1) := by
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hexp : i + 1 + 1 + n - (r + 1) = i + 1 + n - r := by omega
          rw [hexp]
        · have hexp : 0 + 1 + n - (r + 1) = n - r := by omega
          rw [hexp]
      rw [hnum]

/-- **Subspace interval count (Section 2.2, p. 3)**: For $A \le_{\mathbb{F}} X$ with
$\dim_{\mathbb{F}}(X) = k$ and $\dim_{\mathbb{F}}(A) = a$, and any $b \in \mathbb{N}$ with
$a \le b$, the number of $b$-dimensional $\mathbb{F}$-subspaces of $X$ containing $A$ is the
$q$-binomial coefficient $\begin{bmatrix} k - a \\ b - a \end{bmatrix}_q$. -/
theorem card_subspaces_containing_eq_qBinom {F X : Type*} [Field F] [Fintype F]
    [AddCommGroup X] [Module F X] [Fintype X]
    {k a b : ℕ} (hk : Module.finrank F X = k)
    (A : Submodule F X) (hA : Module.finrank F A = a) (hab : a ≤ b)
    [DecidablePred (fun B : Submodule F X ↦ Module.finrank F B = b ∧ A ≤ B)] :
    (Finset.univ.filter (fun B : Submodule F X ↦ Module.finrank F B = b ∧ A ≤ B)).card =
      qBinom (Fintype.card F) (k - a) (b - a) := by
  classical
  rw [Finset.filter_congr_decidable]
  have h :=
    Submodule.card_le_and_le_and_finrank_eq (u := A) (a := (⊤ : Submodule F X)) le_top (b - a)
  rw [finrank_top, hk, hA, Nat.add_sub_of_le hab] at h
  rw [← h]
  congr 1
  ext B
  simp [and_comm]

end QBinomialPreliminaries

/-! ### Proposition 2.1: Subspace $\omega$-weight identities (Equations 2.7 and 2.8) -/

section Proposition2_1

variable {F Ω X : Type*} [Field F] [Fintype F] [Fintype Ω]
  [AddCommGroup X] [Module F X]

/-- Coordinate double-counting lemma in the proof of Proposition 2.1 (Section 3, p. 4):
for any subspace $B \le_{\mathbb{F}} X$ with $\dim_{\mathbb{F}}(B) = m$ and any $i \in
\chi(f[B])$, the number of $\theta \in B$ with $(f(\theta))_i \neq 0$ equals $q^m - q^{m-1}$. -/
private theorem card_filter_apply_ne_zero_of_mem_subspaceChi
    (f : X →ₗ[F] (Ω → F)) (B : Submodule F X) [Fintype B] {m : ℕ} (hB : Module.finrank F B = m)
    {i : Ω} (hi : i ∈ subspaceChi (B.map f))
    [DecidablePred (fun θ : B ↦ f θ i ≠ 0)] :
    (Finset.univ.filter (fun θ : B ↦ f θ i ≠ 0)).card =
      Fintype.card F ^ m - Fintype.card F ^ (m - 1) := by
  classical
  rw [Finset.filter_congr_decidable]
  let φ : B →ₗ[F] F := (LinearMap.proj i).comp (f.domRestrict B)
  rcases mem_subspaceChi.mp hi with ⟨_, ⟨θ₀, hθ₀B, rfl⟩, hθ₀i⟩
  let v₀ : B := ⟨θ₀, hθ₀B⟩
  have hφ_ne : φ v₀ ≠ 0 := hθ₀i
  have hsurj : Function.Surjective φ := fun c ↦
    ⟨(c * (φ v₀)⁻¹) • v₀, by
      rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hφ_ne, mul_one]⟩
  have hrange : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hker_dim : Module.finrank F (LinearMap.ker φ) = m - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, hB] at hrn
    omega
  have hcard_B : Fintype.card B = Fintype.card F ^ m := by
    rw [Module.card_eq_pow_finrank (K := F) (V := B), hB]
  have hcard_ker : Fintype.card (LinearMap.ker φ) = Fintype.card F ^ (m - 1) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker φ), hker_dim]
  have hpart :=
    Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset B))
      (p := fun θ : B ↦ f θ i ≠ 0)
  have hnot :
      (Finset.univ.filter (fun θ : B ↦ ¬ f θ i ≠ 0)).card = Fintype.card (LinearMap.ker φ) := by
    rw [Fintype.card_subtype]
    congr 1
    ext θ
    simp [φ, LinearMap.mem_ker]
  rw [Finset.card_univ, hcard_B, hnot, hcard_ker] at hpart
  omega

/-- **Proposition 2.1, Equation (2.7)**: For any subspace $B \le_{\mathbb{F}} X$ with
$\dim_{\mathbb{F}}(B) = m$ and any $f \in \mathrm{Hom}_{\mathbb{F}}(X, \mathbf{H})$,
$$\sum_{\theta \in B} \mathrm{wt}(f(\theta)) = (q^m - q^{m-1}) \mathrm{Wt}(f[B]).$$ -/
theorem sum_wt_subspace_eq (ω : Ω → ℝ) (f : X →ₗ[F] (Ω → F))
    (B : Submodule F X) [Fintype B] {m : ℕ} (hB : Module.finrank F B = m) :
    ∑ θ : B, wt ω (f θ) =
      ((Fintype.card F : ℝ) ^ m - (Fintype.card F : ℝ) ^ (m - 1)) * subspaceWt ω (B.map f) := by
  classical
  have hswap :
      ∑ θ : B, wt ω (f θ) =
        ∑ i ∈ subspaceChi (B.map f),
          ((Finset.univ.filter (fun θ : B ↦ f θ i ≠ 0)).card : ℝ) * ω i := by
    simp only [wt_def]
    calc
      ∑ θ : B, ∑ i ∈ supp (f θ), ω i
        = ∑ θ : B, ∑ i : Ω, if f θ i ≠ 0 then ω i else 0 := by
            refine Finset.sum_congr rfl fun θ _ ↦ ?_
            rw [← Finset.sum_filter, supp_def]
      _ = ∑ i : Ω, ∑ θ : B, if f θ i ≠ 0 then ω i else 0 := Finset.sum_comm
      _ = ∑ i : Ω, ((Finset.univ.filter (fun θ : B ↦ f θ i ≠ 0)).card : ℝ) * ω i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ i ∈ subspaceChi (B.map f),
            ((Finset.univ.filter (fun θ : B ↦ f θ i ≠ 0)).card : ℝ) * ω i := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
            have h0 : Finset.univ.filter (fun θ : B ↦ f θ i ≠ 0) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro θ hθ
              rw [Finset.mem_filter] at hθ
              exact hi (mem_subspaceChi.mpr ⟨f θ, ⟨θ, θ.2, rfl⟩, hθ.2⟩)
            simp [h0]
  rw [hswap, subspaceWt_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hB0 : B = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    subst hB0
    simp at hi
  have hle : Fintype.card F ^ (m - 1) ≤ Fintype.card F ^ m :=
    Nat.pow_le_pow_right Fintype.card_pos (by omega)
  rw [card_filter_apply_ne_zero_of_mem_subspaceChi f B hB hi, Nat.cast_sub hle,
    Nat.cast_pow, Nat.cast_pow]

/-- **Proposition 2.1, Equation (2.7) (integer-exponent form)**: For $B \le_{\mathbb{F}} X$ with
$\dim_{\mathbb{F}}(B) = m$,
$\sum_{\theta \in B} \mathrm{wt}(f(\theta)) = (q^m - q^{m-1}) \mathrm{Wt}(f[B])$ over $\mathbb{R}$
with integer powers $q^m$ and $q^{m-1}$. -/
theorem sum_wt_subspace_eq_zpow (ω : Ω → ℝ) (f : X →ₗ[F] (Ω → F))
    (B : Submodule F X) [Fintype B] {m : ℕ} (hB : Module.finrank F B = m) :
    ∑ θ : B, wt ω (f θ) =
      ((Fintype.card F : ℝ) ^ (m : ℤ) - (Fintype.card F : ℝ) ^ ((m : ℤ) - 1)) *
        subspaceWt ω (B.map f) := by
  rw [sum_wt_subspace_eq ω f B hB]
  rcases eq_or_ne m 0 with rfl | hm
  · have hB0 : B = ⊥ := Submodule.finrank_eq_zero.mp hB
    subst hB0
    simp
  · have hm1 : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by omega
    rw [← zpow_natCast, ← zpow_natCast (Fintype.card F : ℝ) (m - 1), hm1]

/-- **Proposition 2.1, Equation (2.7) (cardinality form, Section 3, p. 5)**: For any subspace
$B \le_{\mathbb{F}} X$,
$\sum_{\theta \in B} \mathrm{wt}(f(\theta)) = |B|(1 - q^{-1}) \mathrm{Wt}(f[B])$. -/
theorem sum_wt_subspace_eq_card_mul (ω : Ω → ℝ) (f : X →ₗ[F] (Ω → F))
    (B : Submodule F X) [Fintype B] :
    ∑ θ : B, wt ω (f θ) =
      (Fintype.card B : ℝ) * (1 - (Fintype.card F : ℝ)⁻¹) * subspaceWt ω (B.map f) := by
  rw [sum_wt_subspace_eq_zpow ω f B rfl,
    Module.card_eq_pow_finrank (K := F) (V := B), Nat.cast_pow]
  have hq : (Fintype.card F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [zpow_sub_one₀ hq, zpow_natCast, mul_sub, mul_one]

/-- Filter-sum variant of Proposition 2.1 (Equation 2.7) summing over
$\theta \in X$ with $\theta \in B$. -/
theorem sum_filter_mem_wt_eq [Fintype X] (ω : Ω → ℝ) (f : X →ₗ[F] (Ω → F))
    (B : Submodule F X) {m : ℕ} (hB : Module.finrank F B = m)
    [DecidablePred (· ∈ B)] :
    (∑ θ ∈ Finset.univ.filter (· ∈ B), wt ω (f θ)) =
      ((Fintype.card F : ℝ) ^ m - (Fintype.card F : ℝ) ^ (m - 1)) * subspaceWt ω (B.map f) := by
  classical
  rw [← sum_wt_subspace_eq ω f B hB]
  exact Finset.sum_subtype (Finset.univ.filter (· ∈ B)) (fun _ ↦ by simp) (fun θ ↦ wt ω (f θ))

/-- **Proposition 2.1, Equation (2.8)**: Let $\dim_{\mathbb{F}}(X) = k \ge 1$,
$a \in \{0, 1, \dots, k-1\}$, $A \le_{\mathbb{F}} X$ with $\dim_{\mathbb{F}}(A) = a$, and
$m \in \{a+1, \dots, k\}$. Then
$$\sum_{\substack{B \le_{\mathbb{F}} X \\ \dim_{\mathbb{F}}(B) = m,\ A \le B}} \mathrm{Wt}(f[B])
= q^{k-m} \begin{bmatrix} k-a-1 \\ m-a-1 \end{bmatrix}_q \mathrm{Wt}(f[X])
+ \begin{bmatrix} k-a-1 \\ m-a \end{bmatrix}_q \mathrm{Wt}(f[A]).$$ -/
theorem sum_subspaceWt_containing_eq [Fintype X] (ω : Ω → ℝ) (f : X →ₗ[F] (Ω → F))
    {k a m : ℕ} (hk : Module.finrank F X = k) (ha : a < k)
    (A : Submodule F X) (hA : Module.finrank F A = a)
    (ham : a + 1 ≤ m) (hmk : m ≤ k)
    [DecidablePred (fun B : Submodule F X ↦ Module.finrank F B = m ∧ A ≤ B)] :
    (∑ B ∈ Finset.univ.filter (fun B : Submodule F X ↦ Module.finrank F B = m ∧ A ≤ B),
        subspaceWt ω (B.map f)) =
      (Fintype.card F : ℝ) ^ (k - m) *
        qBinom (Fintype.card F : ℝ) (k - a - 1) (m - a - 1) *
        subspaceWt ω ((⊤ : Submodule F X).map f) +
      qBinom (Fintype.card F : ℝ) (k - a - 1) (m - a) *
        subspaceWt ω (A.map f) := by
  classical
  rw [Finset.filter_congr_decidable]
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq_real : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hm_pos : 1 ≤ m := by omega
  have hqm_pos : (0 : ℝ) < (q : ℝ) ^ m - (q : ℝ) ^ (m - 1) := by
    have hlt : (q : ℝ) ^ (m - 1) < (q : ℝ) ^ m :=
      pow_lt_pow_right₀ hq_real (by omega)
    linarith
  apply mul_left_cancel₀ (ne_of_gt hqm_pos)
  rw [Finset.mul_sum]
  let S := Finset.univ.filter (fun B : Submodule F X ↦ Module.finrank F B = m ∧ A ≤ B)
  have h1 :
      ∑ B ∈ S, ((q : ℝ) ^ m - (q : ℝ) ^ (m - 1)) * subspaceWt ω (B.map f) =
        ∑ B ∈ S, ∑ θ ∈ Finset.univ.filter (· ∈ B), wt ω (f θ) := by
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    rw [Finset.mem_filter] at hB
    exact (sum_filter_mem_wt_eq ω f B hB.2.1).symm
  have h2 :
      (∑ B ∈ S, ∑ θ ∈ Finset.univ.filter (· ∈ B), wt ω (f θ)) =
        ∑ θ : X, ((S.filter (fun B ↦ θ ∈ B)).card : ℝ) * wt ω (f θ) := by
    calc
      (∑ B ∈ S, ∑ θ ∈ Finset.univ.filter (· ∈ B), wt ω (f θ))
        = ∑ B ∈ S, ∑ θ : X, if θ ∈ B then wt ω (f θ) else 0 := by
            refine Finset.sum_congr rfl fun B _ ↦ ?_
            rw [← Finset.sum_filter]
      _ = ∑ θ : X, ∑ B ∈ S, if θ ∈ B then wt ω (f θ) else 0 := Finset.sum_comm
      _ = ∑ θ : X, ((S.filter (fun B ↦ θ ∈ B)).card : ℝ) * wt ω (f θ) := by
            refine Finset.sum_congr rfl fun θ _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcount_in (θ : X) (hθ : θ ∈ A) :
      (S.filter (fun B ↦ θ ∈ B)).card = qBinom q (k - a) (m - a) := by
    have heq : S.filter (fun B ↦ θ ∈ B) = S := by
      ext B
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
      exact fun h ↦ h.2 hθ
    rw [heq]
    exact card_subspaces_containing_eq_qBinom hk A hA (by omega)
  have hcount_out (θ : X) (hθ : θ ∉ A) :
      (S.filter (fun B ↦ θ ∈ B)).card = qBinom q (k - a - 1) (m - a - 1) := by
    have hdim_sup : Module.finrank F ↥(A ⊔ F ∙ θ) = a + 1 := by
      rw [Submodule.finrank_sup_span_singleton hθ, hA]
    have heq :
        S.filter (fun B ↦ θ ∈ B) =
          Finset.univ.filter (fun B : Submodule F X ↦ Module.finrank F B = m ∧ A ⊔ F ∙ θ ≤ B) := by
      ext B
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, sup_le_iff,
        Submodule.span_singleton_le_iff_mem, and_assoc]
    rw [heq]
    have hcard := card_subspaces_containing_eq_qBinom hk (A ⊔ F ∙ θ) hdim_sup ham
    have hsub1 : k - (a + 1) = k - a - 1 := by omega
    have hsub2 : m - (a + 1) = m - a - 1 := by omega
    rw [hsub1, hsub2] at hcard
    exact hcard
  have h3 :
      (∑ θ : X, ((S.filter (fun B ↦ θ ∈ B)).card : ℝ) * wt ω (f θ)) =
        qBinom (q : ℝ) (k - a - 1) (m - a - 1) * (∑ θ : X, wt ω (f θ)) +
          (qBinom (q : ℝ) (k - a) (m - a) - qBinom (q : ℝ) (k - a - 1) (m - a - 1)) *
            (∑ θ ∈ Finset.univ.filter (· ∈ A), wt ω (f θ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset X) (· ∈ A)]
    have h_in :
        (∑ θ ∈ Finset.univ.filter (· ∈ A), ((S.filter (fun B ↦ θ ∈ B)).card : ℝ) * wt ω (f θ)) =
          qBinom (q : ℝ) (k - a) (m - a) * ∑ θ ∈ Finset.univ.filter (· ∈ A), wt ω (f θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ hθ ↦ ?_
      rw [Finset.mem_filter] at hθ
      rw [hcount_in θ hθ.2, natCast_qBinom]
    have h_out :
        (∑ θ ∈ Finset.univ.filter (· ∉ A), ((S.filter (fun B ↦ θ ∈ B)).card : ℝ) * wt ω (f θ)) =
          qBinom (q : ℝ) (k - a - 1) (m - a - 1) *
            ∑ θ ∈ Finset.univ.filter (· ∉ A), wt ω (f θ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun θ hθ ↦ ?_
      rw [Finset.mem_filter] at hθ
      rw [hcount_out θ hθ.2, natCast_qBinom]
    have h_tot :
        (∑ θ : X, wt ω (f θ)) =
          (∑ θ ∈ Finset.univ.filter (· ∈ A), wt ω (f θ)) +
            (∑ θ ∈ Finset.univ.filter (· ∉ A), wt ω (f θ)) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset X) (· ∈ A) _).symm
    rw [h_in, h_out, h_tot]
    ring
  have hpascal :
      qBinom (q : ℝ) (k - a) (m - a) - qBinom (q : ℝ) (k - a - 1) (m - a - 1) =
        (q : ℝ) ^ (m - a) * qBinom (q : ℝ) (k - a - 1) (m - a) := by
    have hsucc := qBinom_succ_succ (q : ℝ) (k - a - 1) (m - a - 1)
    have hs1 : k - a - 1 + 1 = k - a := by omega
    have hs2 : m - a - 1 + 1 = m - a := by omega
    rw [hs1, hs2] at hsucc
    linarith
  have htop_sum :
      (∑ θ : X, wt ω (f θ)) =
        ((q : ℝ) ^ k - (q : ℝ) ^ (k - 1)) * subspaceWt ω ((⊤ : Submodule F X).map f) := by
    have htop := sum_filter_mem_wt_eq ω f (⊤ : Submodule F X) (by rw [finrank_top, hk])
    have huniv : Finset.univ.filter (· ∈ (⊤ : Submodule F X)) = Finset.univ := by
      ext θ
      simp
    rw [huniv] at htop
    exact htop
  have htop_pow :
      (q : ℝ) ^ k - (q : ℝ) ^ (k - 1) =
        ((q : ℝ) ^ m - (q : ℝ) ^ (m - 1)) * (q : ℝ) ^ (k - m) := by
    have hk1 : (q : ℝ) ^ (m - 1) * (q : ℝ) ^ (k - m) = (q : ℝ) ^ (k - 1) := by
      rw [← pow_add, (by omega : m - 1 + (k - m) = k - 1)]
    have hk2 : (q : ℝ) ^ m * (q : ℝ) ^ (k - m) = (q : ℝ) ^ k := by
      rw [← pow_add, (by omega : m + (k - m) = k)]
    linarith
  have hA_term :
      (q : ℝ) ^ (m - a) * qBinom (q : ℝ) (k - a - 1) (m - a) *
          (∑ θ ∈ Finset.univ.filter (· ∈ A), wt ω (f θ)) =
        ((q : ℝ) ^ m - (q : ℝ) ^ (m - 1)) *
          (qBinom (q : ℝ) (k - a - 1) (m - a) * subspaceWt ω (A.map f)) := by
    rw [sum_filter_mem_wt_eq ω f A hA]
    rcases eq_or_ne a 0 with rfl | ha0
    · have hA0 : A = ⊥ := Submodule.finrank_eq_zero.mp hA
      subst hA0
      simp
    · have ha1 : (q : ℝ) ^ (m - a) * (q : ℝ) ^ (a - 1) = (q : ℝ) ^ (m - 1) := by
        rw [← pow_add, (by omega : m - a + (a - 1) = m - 1)]
      have ha2 : (q : ℝ) ^ (m - a) * (q : ℝ) ^ a = (q : ℝ) ^ m := by
        rw [← pow_add, (by omega : m - a + a = m)]
      calc
        (q : ℝ) ^ (m - a) * qBinom (q : ℝ) (k - a - 1) (m - a) *
            (((q : ℝ) ^ a - (q : ℝ) ^ (a - 1)) * subspaceWt ω (A.map f))
          = ((q : ℝ) ^ (m - a) * (q : ℝ) ^ a - (q : ℝ) ^ (m - a) * (q : ℝ) ^ (a - 1)) *
              (qBinom (q : ℝ) (k - a - 1) (m - a) * subspaceWt ω (A.map f)) := by ring
        _ = ((q : ℝ) ^ m - (q : ℝ) ^ (m - 1)) *
              (qBinom (q : ℝ) (k - a - 1) (m - a) * subspaceWt ω (A.map f)) := by
              rw [ha1, ha2]
  rw [h1, h2, h3, hpascal, htop_sum, htop_pow, hA_term]
  ring

end Proposition2_1

/-! ### Theorem 2.1: Necessary and sufficient conditions for local $\omega$-equivalence -/

section Theorem2_1

variable {F Ω X : Type*} [Field F] [AddCommGroup X] [Module F X]

/-- **Theorem 2.1(1) (Forward direction)**: If $f, g \in \mathrm{Hom}_{\mathbb{F}}(X, \mathbf{H})$
are locally $\omega$-equivalent, then $\mathrm{Wt}(f[B]) = \mathrm{Wt}(g[B])$ for all
$B \le_{\mathbb{F}} X$. -/
theorem LocallyEquivalent.subspaceWt_map_eq [Fintype Ω] [Finite F] [FiniteDimensional F X]
    {ω : Ω → ℝ} {f g : X →ₗ[F] (Ω → F)}
    (hfg : LocallyEquivalent ω f g) (B : Submodule F X) :
    subspaceWt ω (B.map f) = subspaceWt ω (B.map g) := by
  cases nonempty_fintype F
  have : Finite B := Module.finite_of_finite F
  cases nonempty_fintype B
  rcases eq_or_ne B ⊥ with rfl | hB
  · simp
  · have hm_pos : 1 ≤ Module.finrank F B :=
      Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ hB (Submodule.finrank_eq_zero.mp h0))
    have hq_real : (1 : ℝ) < (Fintype.card F : ℝ) := by
      exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
    have hqm_pos :
        (0 : ℝ) < (Fintype.card F : ℝ) ^ Module.finrank F B -
          (Fintype.card F : ℝ) ^ (Module.finrank F B - 1) := by
      have hlt :
          (Fintype.card F : ℝ) ^ (Module.finrank F B - 1) <
            (Fintype.card F : ℝ) ^ Module.finrank F B :=
        pow_lt_pow_right₀ hq_real (by omega)
      linarith
    apply mul_left_cancel₀ (ne_of_gt hqm_pos)
    rw [← sum_wt_subspace_eq ω f B rfl, ← sum_wt_subspace_eq ω g B rfl]
    exact Finset.sum_congr rfl fun θ _ ↦ hfg θ

/-- **Theorem 2.1(1) (Converse direction)**: Let $\dim_{\mathbb{F}}(X) = k \ge 1$ and
$f, g \in \mathrm{Hom}_{\mathbb{F}}(X, \mathbf{H})$. If there exists $m \in \{1, \dots, k-1\}$
such that $\mathrm{Wt}(f[B]) = \mathrm{Wt}(g[B])$ for all $B \le_{\mathbb{F}} X$ with
$\dim_{\mathbb{F}}(B) = m$, then $f$ and $g$ are locally $\omega$-equivalent. -/
theorem locallyEquivalent_of_subspaceWt_map_eq [Fintype Ω] [Finite F] [FiniteDimensional F X]
    {ω : Ω → ℝ} {f g : X →ₗ[F] (Ω → F)} {k m : ℕ} (hk : Module.finrank F X = k)
    (hm1 : 1 ≤ m) (hmk : m ≤ k - 1)
    (hB : ∀ B : Submodule F X, Module.finrank F B = m →
      subspaceWt ω (B.map f) = subspaceWt ω (B.map g)) :
    LocallyEquivalent ω f g := by
  classical
  cases nonempty_fintype F
  have : Finite X := Module.finite_of_finite F
  cases nonempty_fintype X
  have hk2 : 2 ≤ k := by omega
  have hmk_le : m ≤ k := by omega
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (Fintype.card_pos (α := F))
  -- Step 1: Apply Equation (2.8) with a = 0 and A = ⊥ to deduce Wt(f[X]) = Wt(g[X]).
  have htop_eq :
      subspaceWt ω ((⊤ : Submodule F X).map f) = subspaceWt ω ((⊤ : Submodule F X).map g) := by
    have hsum_eq :
        (∑ B ∈ Finset.univ.filter
            (fun B : Submodule F X ↦ Module.finrank F B = m ∧ (⊥ : Submodule F X) ≤ B),
          subspaceWt ω (B.map f)) =
        (∑ B ∈ Finset.univ.filter
            (fun B : Submodule F X ↦ Module.finrank F B = m ∧ (⊥ : Submodule F X) ≤ B),
          subspaceWt ω (B.map g)) := by
      refine Finset.sum_congr rfl fun B hBm ↦ ?_
      rw [Finset.mem_filter] at hBm
      exact hB B hBm.2.1
    rw [sum_subspaceWt_containing_eq ω f hk (by omega : 0 < k) ⊥ (finrank_bot F X) hm1 hmk_le,
      sum_subspaceWt_containing_eq ω g hk (by omega : 0 < k) ⊥ (finrank_bot F X) hm1 hmk_le]
      at hsum_eq
    simp only [Submodule.map_bot, subspaceWt_bot, mul_zero, add_zero, Nat.sub_zero] at hsum_eq
    have hcoeff_pos :
        (0 : ℝ) < (Fintype.card F : ℝ) ^ (k - m) *
          qBinom (Fintype.card F : ℝ) (k - 1) (m - 1) := by
      rw [← natCast_qBinom]
      refine mul_pos (pow_pos hq_pos _) ?_
      have hpos : 0 < qBinom (Fintype.card F) (k - 1) (m - 1) :=
        Nat.qBinom_pos (Fintype.card F) (by omega)
      exact_mod_cast hpos
    exact mul_left_cancel₀ (ne_of_gt hcoeff_pos) hsum_eq
  -- Step 2: Show Wt(f[A]) = Wt(g[A]) for every 1-dimensional subspace A ≤ X.
  have hline_eq (A : Submodule F X) (hA : Module.finrank F A = 1) :
      subspaceWt ω (A.map f) = subspaceWt ω (A.map g) := by
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · exact hB A hA
    · have hsum_A :
          (∑ B ∈ Finset.univ.filter (fun B : Submodule F X ↦ Module.finrank F B = m ∧ A ≤ B),
            subspaceWt ω (B.map f)) =
          (∑ B ∈ Finset.univ.filter (fun B : Submodule F X ↦ Module.finrank F B = m ∧ A ≤ B),
            subspaceWt ω (B.map g)) := by
        refine Finset.sum_congr rfl fun B hBm ↦ ?_
        rw [Finset.mem_filter] at hBm
        exact hB B hBm.2.1
      rw [sum_subspaceWt_containing_eq ω f hk (by omega : 1 < k) A hA hm2 hmk_le,
        sum_subspaceWt_containing_eq ω g hk (by omega : 1 < k) A hA hm2 hmk_le, htop_eq]
        at hsum_A
      have hcancel := add_left_cancel hsum_A
      have hqbinom_pos : (0 : ℝ) < qBinom (Fintype.card F : ℝ) (k - 1 - 1) (m - 1) := by
        rw [← natCast_qBinom]
        have hpos : 0 < qBinom (Fintype.card F) (k - 1 - 1) (m - 1) :=
          Nat.qBinom_pos (Fintype.card F) (by omega : m - 1 ≤ k - 1 - 1)
        exact_mod_cast hpos
      exact mul_left_cancel₀ (ne_of_gt hqbinom_pos) hcancel
  -- Step 3: Deduce wt(f(θ)) = wt(g(θ)) for all θ ∈ X.
  intro θ
  rcases eq_or_ne θ 0 with rfl | hθ
  · simp
  · have hdim_span : Module.finrank F (F ∙ θ) = 1 := finrank_span_singleton hθ
    have hspan_eq := hline_eq (F ∙ θ) hdim_span
    rw [Submodule.map_span, Set.image_singleton, subspaceWt_span_singleton,
      Submodule.map_span, Set.image_singleton, subspaceWt_span_singleton] at hspan_eq
    exact hspan_eq

/-- **Support of a basis-represented map (Section 3, Proof of Theorem 2.1(2), p. 5)**:
Let $b = (x_1, \dots, x_k)$ be an $\mathbb{F}$-basis of $X$, $L \in \mathrm{Mat}_{k,\Omega}(
\mathbb{F})$ satisfy $f(\sum_{r=1}^k \gamma_r x_r) = \gamma L$ for all $\gamma \in \mathbb{F}^k$,
and $\tau = \mathrm{colMap}\, L$. Then $\chi(f[X]) = \{i \in \Omega \mid \tau(i) \neq 0\}$. -/
theorem mem_subspaceChi_top_map_iff_colMap_ne_zero [Fintype Ω] {k : ℕ}
    (b : Module.Basis (Fin k) F X) (f : X →ₗ[F] (Ω → F)) (L : Matrix (Fin k) Ω F)
    (hf : ∀ γ : Fin k → F, f (b.equivFun.symm γ) = γ ᵥ* L) (i : Ω) :
    i ∈ subspaceChi ((⊤ : Submodule F X).map f) ↔ colMap L i ≠ 0 := by
  rw [mem_subspaceChi]
  constructor
  · rintro ⟨_, ⟨θ, -, rfl⟩, hfi⟩
    have hθ := hf (b.equivFun θ)
    rw [LinearEquiv.symm_apply_apply] at hθ
    rw [hθ, vecMul_apply_eq_dotProduct_colMap] at hfi
    intro h0
    rw [h0, dotProduct_zero] at hfi
    exact hfi rfl
  · intro hne
    have hex : ∃ r : Fin k, colMap L i r ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    rcases hex with ⟨r, hr⟩
    refine ⟨f (b.equivFun.symm (Pi.single r 1)), ⟨b.equivFun.symm (Pi.single r 1), trivial, rfl⟩,
      ?_⟩
    rw [hf, vecMul_apply_eq_dotProduct_colMap, single_dotProduct, one_mul]
    exact hr

/-- **Support of the image of a coordinate subspace $U \le \mathbb{F}^k$ (Section 3, p. 5)**:
For $U \le_{\mathbb{F}} \mathbb{F}^k$ and $B = \{\sum_{r=1}^k \gamma_r x_r \mid \gamma \in U\}$,
$\chi(f[B]) = \{i \in \Omega \mid \tau(i) \notin U^\perp\}$. -/
theorem mem_subspaceChi_map_basis_subspace_iff_notMem_orthogonalSubspace [Fintype Ω] {k : ℕ}
    (b : Module.Basis (Fin k) F X) (f : X →ₗ[F] (Ω → F)) (L : Matrix (Fin k) Ω F)
    (hf : ∀ γ : Fin k → F, f (b.equivFun.symm γ) = γ ᵥ* L)
    (U : Submodule F (Fin k → F)) (i : Ω) :
    i ∈ subspaceChi ((U.map (b.equivFun.symm : (Fin k → F) →ₗ[F] X)).map f) ↔
      colMap L i ∉ orthogonalSubspace (U : Set (Fin k → F)) := by
  rw [mem_subspaceChi, mem_orthogonalSubspace]
  push Not
  constructor
  · rintro ⟨_, ⟨_, ⟨γ, hγU, rfl⟩, rfl⟩, hfi⟩
    rw [LinearEquiv.coe_coe, hf γ, vecMul_apply_eq_dotProduct_colMap] at hfi
    exact ⟨γ, hγU, hfi⟩
  · rintro ⟨γ, hγU, hdot⟩
    refine ⟨f (b.equivFun.symm γ), ⟨b.equivFun.symm γ, ⟨γ, hγU, rfl⟩, rfl⟩, ?_⟩
    rw [hf γ, vecMul_apply_eq_dotProduct_colMap]
    exact hdot

/-- **Equations (3.1)–(3.2) (Section 3, Proof of Theorem 2.1(2), p. 5)**:
For $U \le_{\mathbb{F}} \mathbb{F}^k$ and $B = \{\sum_{r=1}^k \gamma_r x_r \mid \gamma \in U\}$,
$$\mathrm{Wt}(f[B]) = \mathrm{Wt}(f[X]) -
  \sum_{i \in \chi(f[X]),\ \tau(i) \in U^\perp} \omega(i).$$ -/
theorem subspaceWt_map_basis_subspace_eq [Fintype Ω] (ω : Ω → ℝ) {k : ℕ}
    (b : Module.Basis (Fin k) F X) (f : X →ₗ[F] (Ω → F)) (L : Matrix (Fin k) Ω F)
    (hf : ∀ γ : Fin k → F, f (b.equivFun.symm γ) = γ ᵥ* L)
    (U : Submodule F (Fin k → F))
    [DecidablePred (fun i : Ω ↦ colMap L i ∈ orthogonalSubspace (U : Set (Fin k → F)))] :
    subspaceWt ω ((U.map (b.equivFun.symm : (Fin k → F) →ₗ[F] X)).map f) =
      subspaceWt ω ((⊤ : Submodule F X).map f) -
        ∑ i ∈ (subspaceChi ((⊤ : Submodule F X).map f)).filter
            (fun i ↦ colMap L i ∈ orthogonalSubspace (U : Set (Fin k → F))),
          ω i := by
  classical
  rw [Finset.filter_congr_decidable]
  set B := U.map (b.equivFun.symm : (Fin k → F) →ₗ[F] X)
  have hpart :=
    Finset.sum_filter_add_sum_filter_not
      (subspaceChi ((⊤ : Submodule F X).map f))
      (fun i ↦ colMap L i ∈ orthogonalSubspace (U : Set (Fin k → F))) ω
  have hnot_eq :
      (subspaceChi ((⊤ : Submodule F X).map f)).filter
          (fun i ↦ colMap L i ∉ orthogonalSubspace (U : Set (Fin k → F))) =
        subspaceChi (B.map f) := by
    ext i
    rw [Finset.mem_filter, mem_subspaceChi_top_map_iff_colMap_ne_zero b f L hf,
      mem_subspaceChi_map_basis_subspace_iff_notMem_orthogonalSubspace b f L hf U]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    intro h0
    exact h (h0 ▸ Submodule.zero_mem _)
  rw [hnot_eq] at hpart
  simp only [subspaceWt_def]
  linarith

/-- Partitioning a finite set $S \subseteq \Omega$ on which $\tau(i) \neq 0$ across all
$1$-dimensional subspaces $I \le_{\mathbb{F}} \mathbb{F}^{[k]}$ sums to $\sum_{i \in S} \omega(i)$
(Section 3, p. 5 & p. 6). -/
theorem sum_oneDim_subspaces_colMap_eq (ω : Ω → ℝ) {k : ℕ}
    [Fintype (Submodule F (Fin k → F))]
    (τ : Ω → (Fin k → F)) (S : Finset Ω) (hS : ∀ i ∈ S, τ i ≠ 0)
    [DecidablePred (fun I : Submodule F (Fin k → F) ↦ Module.finrank F I = 1)]
    [∀ I : Submodule F (Fin k → F), DecidablePred (fun i : Ω ↦ τ i ∈ I)] :
    (∑ I ∈ Finset.univ.filter (fun I : Submodule F (Fin k → F) ↦ Module.finrank F I = 1),
        ∑ i ∈ S.filter (fun i ↦ τ i ∈ I), ω i) =
      ∑ i ∈ S, ω i := by
  classical
  have hconv :
      (∑ I ∈ Finset.univ.filter (fun I : Submodule F (Fin k → F) ↦ Module.finrank F I = 1),
          ∑ i ∈ S.filter (fun i ↦ τ i ∈ I), ω i) =
        ∑ i ∈ S,
          ∑ I ∈ (Finset.univ.filter
              (fun I : Submodule F (Fin k → F) ↦ Module.finrank F I = 1)).filter
              (fun I ↦ τ i ∈ I),
            ω i := by
    calc
      (∑ I ∈ Finset.univ.filter (fun I : Submodule F (Fin k → F) ↦ Module.finrank F I = 1),
          ∑ i ∈ S.filter (fun i ↦ τ i ∈ I), ω i)
        = ∑ I ∈ Finset.univ.filter (fun I : Submodule F (Fin k → F) ↦ Module.finrank F I = 1),
            ∑ i ∈ S, if τ i ∈ I then ω i else 0 := by
              refine Finset.sum_congr rfl fun I _ ↦ ?_
              rw [← Finset.sum_filter]
      _ = ∑ i ∈ S,
            ∑ I ∈ Finset.univ.filter (fun I : Submodule F (Fin k → F) ↦ Module.finrank F I = 1),
              if τ i ∈ I then ω i else 0 := Finset.sum_comm
      _ = ∑ i ∈ S,
            ∑ I ∈ (Finset.univ.filter
                (fun I : Submodule F (Fin k → F) ↦ Module.finrank F I = 1)).filter
                (fun I ↦ τ i ∈ I),
              ω i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← Finset.sum_filter]
  rw [hconv]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have huniq :
      (Finset.univ.filter
          (fun I : Submodule F (Fin k → F) ↦ Module.finrank F I = 1)).filter
          (fun I ↦ τ i ∈ I) =
        {F ∙ τ i} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hdimI, hmem⟩
      have hle : F ∙ τ i ≤ I := by rwa [Submodule.span_singleton_le_iff_mem]
      have hdim_span : Module.finrank F (F ∙ τ i) = 1 := finrank_span_singleton (hS i hi)
      exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm
    · rintro rfl
      exact ⟨finrank_span_singleton (hS i hi), Submodule.mem_span_singleton_self (τ i)⟩
  rw [huniq, Finset.sum_singleton]

/-- **Theorem 2.1(2) (Equation 2.9, proved in Section 3, p. 5)**:
Let $(x_1, \dots, x_k)$ be an $\mathbb{F}$-basis of $X$ ($k \ge 1$), let
$L, M \in \mathrm{Mat}_{k,\Omega}(\mathbb{F})$ satisfy $f(\sum_{i=1}^k \gamma_i x_i) = \gamma L$
and $g(\sum_{i=1}^k \gamma_i x_i) = \gamma M$ for all $\gamma \in \mathbb{F}^k$, and let
$\tau, \eta : \Omega \to \mathbb{F}^{[k]}$ be the column maps of $L$ and $M$, respectively. Then
$f$ and $g$ are locally $\omega$-equivalent if and only if for every $I \le_{\mathbb{F}}
\mathbb{F}^{[k]}$ with $\dim_{\mathbb{F}}(I) = 1$,
$$\sum_{i \in \chi(f[X]),\ \tau(i) \in I} \omega(i)
  = \sum_{i \in \chi(g[X]),\ \eta(i) \in I} \omega(i).$$ -/
theorem locallyEquivalent_iff_sum_colMap_mem_line_eq [Fintype Ω] [Finite F] (ω : Ω → ℝ) {k : ℕ}
    (hk : 1 ≤ k) (b : Module.Basis (Fin k) F X) (f g : X →ₗ[F] (Ω → F))
    (L M : Matrix (Fin k) Ω F)
    (hf : ∀ γ : Fin k → F, f (b.equivFun.symm γ) = γ ᵥ* L)
    (hg : ∀ γ : Fin k → F, g (b.equivFun.symm γ) = γ ᵥ* M)
    [ ∀ I : Submodule F (Fin k → F), DecidablePred (fun i : Ω ↦ colMap L i ∈ I) ]
    [ ∀ I : Submodule F (Fin k → F), DecidablePred (fun i : Ω ↦ colMap M i ∈ I) ] :
    LocallyEquivalent ω f g ↔
      ∀ I : Submodule F (Fin k → F), Module.finrank F I = 1 →
        (∑ i ∈ (subspaceChi ((⊤ : Submodule F X).map f)).filter (fun i ↦ colMap L i ∈ I),
            ω i) =
          (∑ i ∈ (subspaceChi ((⊤ : Submodule F X).map g)).filter (fun i ↦ colMap M i ∈ I),
            ω i) := by
  classical
  cases nonempty_fintype F
  have : FiniteDimensional F X := Module.Finite.of_basis b
  have hfinrank_X : Module.finrank F X = k := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  constructor
  · intro hfg I hI
    have hU_dual : I.euclideanDual.euclideanDual = I :=
      Submodule.euclideanDual_euclideanDual I
    let U := I.euclideanDual
    have hB := hfg.subspaceWt_map_eq (U.map (b.equivFun.symm : (Fin k → F) →ₗ[F] X))
    have htop := hfg.subspaceWt_map_eq ⊤
    have h31 := subspaceWt_map_basis_subspace_eq ω b f L hf U
    have h32 := subspaceWt_map_basis_subspace_eq ω b g M hg U
    rw [orthogonalSubspace_coe_eq_euclideanDual, hU_dual] at h31 h32
    rw [Finset.filter_congr_decidable (p := fun i ↦ colMap L i ∈ I),
      Finset.filter_congr_decidable (p := fun i ↦ colMap M i ∈ I)]
    linarith
  · intro hlines
    have htop_eq :
        subspaceWt ω ((⊤ : Submodule F X).map f) = subspaceWt ω ((⊤ : Submodule F X).map g) := by
      have hLf : ∀ i ∈ subspaceChi ((⊤ : Submodule F X).map f), colMap L i ≠ 0 := fun i hi ↦
        (mem_subspaceChi_top_map_iff_colMap_ne_zero b f L hf i).mp hi
      have hMg : ∀ i ∈ subspaceChi ((⊤ : Submodule F X).map g), colMap M i ≠ 0 := fun i hi ↦
        (mem_subspaceChi_top_map_iff_colMap_ne_zero b g M hg i).mp hi
      rw [subspaceWt_def, subspaceWt_def,
        ← sum_oneDim_subspaces_colMap_eq ω (colMap L) _ hLf,
        ← sum_oneDim_subspaces_colMap_eq ω (colMap M) _ hMg]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [Finset.mem_filter] at hI
      have h := hlines I hI.2
      rwa [Finset.filter_congr_decidable (p := fun i ↦ colMap L i ∈ I),
        Finset.filter_congr_decidable (p := fun i ↦ colMap M i ∈ I)] at h
    rcases eq_or_lt_of_le hk with rfl | hk2
    · -- Case k = 1: X has dimension 1, so every nonzero θ ∈ X spans ⊤.
      intro θ
      rcases eq_or_ne θ 0 with rfl | hθ
      · simp
      · have hspan : (F ∙ θ) = (⊤ : Submodule F X) := by
          apply Submodule.eq_top_of_finrank_eq
          rw [finrank_span_singleton hθ, hfinrank_X]
        have hfθ : wt ω (f θ) = subspaceWt ω ((⊤ : Submodule F X).map f) := by
          rw [← hspan, Submodule.map_span, Set.image_singleton, subspaceWt_span_singleton]
        have hgθ : wt ω (g θ) = subspaceWt ω ((⊤ : Submodule F X).map g) := by
          rw [← hspan, Submodule.map_span, Set.image_singleton, subspaceWt_span_singleton]
        rw [hfθ, hgθ, htop_eq]
    · -- Case k ≥ 2: apply Theorem 2.1(1) with m = k - 1 ∈ {1, ..., k - 1}.
      refine locallyEquivalent_of_subspaceWt_map_eq hfinrank_X (m := k - 1) (by omega) le_rfl ?_
      intro B hB
      let U : Submodule F (Fin k → F) := B.map (b.equivFun : X →ₗ[F] (Fin k → F))
      have hB_eq : U.map (b.equivFun.symm : (Fin k → F) →ₗ[F] X) = B := by
        ext x
        simp [U]
      have hU_dim : Module.finrank F U = k - 1 := by
        rw [← hB]
        exact (b.equivFun.submoduleMap B).symm.finrank_eq
      have hI_dim : Module.finrank F U.euclideanDual = 1 := by
        have h := Submodule.finrank_add_finrank_euclideanDual U
        rw [Fintype.card_fin, hU_dim] at h
        omega
      have h31 := subspaceWt_map_basis_subspace_eq ω b f L hf U
      have h32 := subspaceWt_map_basis_subspace_eq ω b g M hg U
      rw [hB_eq, orthogonalSubspace_coe_eq_euclideanDual] at h31 h32
      have hline := hlines U.euclideanDual hI_dim
      rw [Finset.filter_congr_decidable (p := fun i ↦ colMap L i ∈ U.euclideanDual),
        Finset.filter_congr_decidable (p := fun i ↦ colMap M i ∈ U.euclideanDual)] at hline
      linarith

end Theorem2_1

end Papers.arxiv_2511_00809
