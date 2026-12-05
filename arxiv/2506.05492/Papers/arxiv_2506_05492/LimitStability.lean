module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Martínez-Finkelshtein, Rafael
   Morales, Daniel Perales, "Zeros of orthogonal little 𝑞-Jacobi polynomials: Interlacing and
   monotonicity", arXiv:2506.05492, https://arxiv.org/abs/2506.05492, DOI:
   https://doi.org/10.1090/proc/17603. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05492.LogMesh

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Limit Stability of Zeros, Logarithmic Mesh, and Interlacing

Formalization of Lemma 2.5 (`lemma:limit`) of Martínez-Finkelshtein, Morales, and Perales
(`arXiv:2506.05492`):

1. Pointwise-to-coefficient convergence via Lagrange interpolation
   (`tendsto_coeff_of_tendsto_eval`).
2. Cauchy's root bound (`abs_root_le_one_add_sum_coeff`) and ordered root convergence for monic
   real-rooted polynomials (`tendsto_sortedRootsAsc_of_tendsto_coeff`).
3. Closure of $\overline{\mathbb{P}_n^q}(\mathbb{R}_{>0})$ (`lemma_2_5_closedLogMesh`),
   $\overline{\mathbb{P}_n^q}(\mathbb{R}_{<0})$ (`lemma_2_5_closedLogMesh_Iio`), and weak
   interlacing $\preccurlyeq$ (`lemma_2_5_weakInterlaces`) under sequential limits, together with
   non-monic right-hand $t \to 0^+$ limit wrappers (`tendsto_nhdsWithin_closedLogMesh`,
   `tendsto_nhdsWithin_weakInterlaces_both`).

## Source correspondence

- `little_q-jacobi.tex`, Section 2.1:
  Lemma 2.5 (`lemma_2_5_closedLogMesh`, `lemma_2_5_closedLogMesh_Iio`, `lemma_2_5_weakInterlaces`).
-/

@[expose] public section

open Filter Topology
open scoped Polynomial

namespace Papers.arxiv_2506_05492

/-! ### Limit stability of zeros, logarithmic mesh, and interlacing (Lemma 2.5) -/

section LimitStability

/-- Pointwise convergence on `ℝ` of polynomials of degree `≤ n` implies coefficientwise
convergence along any filter `l`. -/
lemma tendsto_coeff_of_tendsto_eval {ι : Type*} {l : Filter ι} {u : ι → ℝ[X]} {p : ℝ[X]}
    (n : ℕ) (hdeg_u : ∀ᶠ k in l, (u k).natDegree ≤ n) (hdeg_p : p.natDegree ≤ n)
    (heval : ∀ x : ℝ, Tendsto (fun k ↦ (u k).eval x) l (𝓝 (p.eval x))) (j : ℕ) :
    Tendsto (fun k ↦ (u k).coeff j) l (𝓝 (p.coeff j)) := by
  let s : Finset (Fin (n + 1)) := Finset.univ
  let v : Fin (n + 1) → ℝ := fun i ↦ (i : ℝ)
  have hvs : Set.InjOn v s := fun i _ j _ hij ↦ Fin.ext (Nat.cast_injective hij)
  have hcard : s.card = n + 1 := by simp [s]
  have hinterp : ∀ q : ℝ[X], q.natDegree ≤ n →
      q.coeff j = ∑ i ∈ s, q.eval (v i) * (Lagrange.basis s v i).coeff j := by
    intro q hq
    have hdeg_lt : q.degree < s.card := by
      rw [hcard]
      by_cases hq0 : q = 0
      · simp [hq0]
      · rw [Polynomial.degree_eq_natDegree hq0]; exact_mod_cast Nat.lt_succ_of_le hq
    have heq := Lagrange.eq_interpolate hvs hdeg_lt
    rw [Lagrange.interpolate_apply] at heq
    conv_lhs => rw [heq]
    rw [Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.coeff_C_mul]
  rw [hinterp p hdeg_p]
  refine (tendsto_finsetSum s fun i _ ↦ (heval (v i)).mul_const _).congr' ?_
  filter_upwards [hdeg_u] with k hk
  exact (hinterp (u k) hk).symm

/-- Cauchy root bound: every root `r` of a monic polynomial `f` of degree `n` satisfies
`|r| ≤ 1 + ∑ j ∈ Finset.range n, |f.coeff j|`. -/
lemma abs_root_le_one_add_sum_coeff {f : ℝ[X]} (hf : f.Monic) {r : ℝ} (hr : r ∈ f.roots) :
    |r| ≤ 1 + ∑ j ∈ Finset.range f.natDegree, |f.coeff j| := by
  have hev : f.eval r = 0 := (Polynomial.mem_roots hf.ne_zero).mp hr
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.range f.natDegree, |f.coeff j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rcases le_or_gt |r| 1 with hr1 | hr1
  · linarith
  · have hdeg_pos : 1 ≤ f.natDegree := by
      by_contra h0
      have hd0 : f.natDegree = 0 := by omega
      have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hd0
      rw [hf1] at hev; simp at hev
    have hsplit : f.eval r =
        r ^ f.natDegree + ∑ j ∈ Finset.range f.natDegree, f.coeff j * r ^ j := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, Polynomial.coeff_natDegree,
        hf.leadingCoeff, one_mul, add_comm]
    have hpow_eq : |r| ^ f.natDegree = |∑ j ∈ Finset.range f.natDegree, f.coeff j * r ^ j| := by
      rw [← abs_pow]
      have hneg : r ^ f.natDegree = -(∑ j ∈ Finset.range f.natDegree, f.coeff j * r ^ j) := by
        linarith
      rw [hneg, abs_neg]
    have hpow_le : |r| ^ f.natDegree ≤
        (∑ j ∈ Finset.range f.natDegree, |f.coeff j|) * |r| ^ (f.natDegree - 1) := by
      rw [hpow_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [abs_mul, abs_pow]
      have hhj : j < f.natDegree := Finset.mem_range.mp hj
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hr1.le (by omega)) (abs_nonneg _)
    have hpow_succ : |r| ^ f.natDegree = |r| * |r| ^ (f.natDegree - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hdeg_pos, pow_succ']
    have hr_pos : 0 < |r| ^ (f.natDegree - 1) := pow_pos (by linarith) _
    have hle_sum : |r| ≤ ∑ j ∈ Finset.range f.natDegree, |f.coeff j| := by
      nlinarith
    linarith

private lemma eval_prod_X_sub_C_fin {n : ℕ} (w : Fin n → ℝ) (x : ℝ) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (w i))).eval x = ∏ i : Fin n, (x - w i) := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

private lemma roots_prod_X_sub_C_fin {n : ℕ} (w : Fin n → ℝ) :
    (∏ i : Fin n, (Polynomial.X - Polynomial.C (w i))).roots = (List.ofFn w : Multiset ℝ) := by
  have hprod : (∏ i : Fin n, (Polynomial.X - Polynomial.C (w i))) =
      (((List.ofFn w : Multiset ℝ).map fun r ↦ Polynomial.X - Polynomial.C r)).prod := by
    rw [Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_getElem]
    refine Finset.prod_equiv (finCongr (by simp)) (fun _ ↦ by simp) fun i _ ↦ by simp
  rw [hprod, Polynomial.roots_multiset_prod_X_sub_C]

/-- **Ordered root convergence**: if monic splitting polynomials `u k` of degree `n` converge
coefficientwise to `p` of degree `≤ n`, then `p` is monic of degree `n`, splits over `ℝ`,
and its ascending roots are the limits of the ascending roots of `u k`. -/
theorem tendsto_sortedRootsAsc_of_tendsto_coeff {u : ℕ → ℝ[X]} {p : ℝ[X]} (n : ℕ)
    (hu : ∀ᶠ k in atTop, IsMonicRealRootedDeg n (u k))
    (hp_deg : p.natDegree ≤ n)
    (hcoeff : ∀ j ≤ n, Tendsto (fun k ↦ (u k).coeff j) atTop (𝓝 (p.coeff j))) :
    IsMonicRealRootedDeg n p ∧
      ∀ i < n,
        Tendsto (fun k ↦ (sortedRootsAsc (u k)).getD i 0) atTop
          (𝓝 ((sortedRootsAsc p).getD i 0)) := by
  have hcoeff_n : p.coeff n = 1 := by
    have h2 : Tendsto (fun k ↦ (u k).coeff n) atTop (𝓝 (1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hu] with k hk
      rw [← hk.2.2, ← Polynomial.leadingCoeff, hk.1.leadingCoeff]
    exact tendsto_nhds_unique (hcoeff n le_rfl) h2
  have hp_monic : p.Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one n hp_deg hcoeff_n
  have hp_deg_eq : p.natDegree = n :=
    le_antisymm hp_deg (Polynomial.le_natDegree_of_ne_zero (hcoeff_n ▸ one_ne_zero))
  have hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ k in atTop,
      ∀ r ∈ (u k).roots, r ∈ Set.Icc (-B) B := by
    have hsum_tend : Tendsto (fun k ↦ ∑ j ∈ Finset.range n, |(u k).coeff j|) atTop
        (𝓝 (∑ j ∈ Finset.range n, |p.coeff j|)) :=
      tendsto_finsetSum _ fun j hj ↦ (hcoeff j (Finset.mem_range.mp hj).le).abs
    obtain ⟨N, hN⟩ :=
      (hsum_tend.eventually (Metric.ball_mem_nhds _ zero_lt_one)).exists_forall_of_atTop
    let B : ℝ := 2 + ∑ j ∈ Finset.range n, |p.coeff j|
    have hB0 : 0 ≤ B := by
      have : 0 ≤ ∑ j ∈ Finset.range n, |p.coeff j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    refine ⟨B, hB0, ?_⟩
    filter_upwards [hu, eventually_ge_atTop N] with k hk hkN r hr
    have hr_le := abs_root_le_one_add_sum_coeff hk.1 hr
    rw [hk.2.2] at hr_le
    have hball := hN k hkN
    rw [Real.dist_eq, abs_lt] at hball
    rw [Set.mem_Icc, ← abs_le]
    linarith
  obtain ⟨B, _, hroots_bd⟩ := hbound
  let v : ℕ → Fin n → ℝ := fun k i ↦ (sortedRootsAsc (u k)).getD i.val 0
  have hv_mem : ∀ᶠ k in atTop, v k ∈ Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-B) B) := by
    filter_upwards [hu, hroots_bd] with k hk hbd i _
    have hlen : i.val < (sortedRootsAsc (u k)).length := by
      rw [length_sortedRootsAsc_of_splits hk.2.1, hk.2.2]; exact i.isLt
    simp only [v, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
    exact hbd _ (mem_sortedRootsAsc.mp (List.getElem_mem hlen))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hu.and (hroots_bd.and hv_mem))
  have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-B) B)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsubseq_conv : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w : Fin n → ℝ,
        Tendsto (v ∘ φ ∘ ψ) atTop (𝓝 w) ∧
        p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (w i)) ∧
        (List.ofFn w).Pairwise (· ≤ ·) := by
    intro φ hφ
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hφ.eventually (eventually_ge_atTop N₀))
    let v' : ℕ → Fin n → ℝ := fun m ↦ v (φ (m + N₁))
    have hv'_mem : ∀ m : ℕ, v' m ∈ Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc (-B) B) := fun m ↦
      (hN₀ (φ (m + N₁)) (hN₁ (m + N₁) (Nat.le_add_left N₁ m))).2.2
    obtain ⟨w, _, ψ₀, hψ₀_mono, hψ₀_tend⟩ := hcomp.tendsto_subseq hv'_mem
    refine ⟨fun m ↦ ψ₀ m + N₁, fun a b hab ↦ Nat.add_lt_add_right (hψ₀_mono hab) N₁, w,
      hψ₀_tend, ?_, ?_⟩
    · apply Polynomial.funext
      intro x
      have heval_u : Tendsto (fun m ↦ (u (φ (ψ₀ m + N₁))).eval x) atTop (𝓝 (p.eval x)) := by
        have hsub : Tendsto (fun m ↦ φ (ψ₀ m + N₁)) atTop atTop :=
          hφ.comp ((tendsto_add_atTop_nat N₁).comp hψ₀_mono.tendsto_atTop)
        have hsum_eq : ∀ q : ℝ[X], q.natDegree ≤ n →
            q.eval x = ∑ j ∈ Finset.range (n + 1), q.coeff j * x ^ j := fun q hq ↦
          Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq) x
        rw [hsum_eq p hp_deg]
        refine (tendsto_finsetSum _ fun j hj ↦
          ((hcoeff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).comp
            hsub).mul_const _).congr' ?_
        filter_upwards with m
        have hkm := (hN₀ (φ (ψ₀ m + N₁)) (hN₁ _ (Nat.le_add_left N₁ (ψ₀ m)))).1
        exact (hsum_eq _ hkm.2.2.le).symm
      have heval_u_prod : Tendsto (fun m ↦ (u (φ (ψ₀ m + N₁))).eval x) atTop
          (𝓝 (∏ i : Fin n, (x - w i))) := by
        have hlim : Tendsto (fun m ↦ ∏ i : Fin n, (x - v' (ψ₀ m) i)) atTop
            (𝓝 (∏ i : Fin n, (x - w i))) := by
          have hgen : ∀ s : Finset (Fin n),
              Tendsto (fun m ↦ ∏ i ∈ s, (x - v' (ψ₀ m) i)) atTop (𝓝 (∏ i ∈ s, (x - w i))) := by
            intro s
            refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
            simp only [Finset.prod_insert ha]
            exact (tendsto_const_nhds.sub ((continuous_apply a).tendsto w |>.comp hψ₀_tend)).mul ih
          exact hgen Finset.univ
        refine hlim.congr fun m ↦ ?_
        have hkm := (hN₀ (φ (ψ₀ m + N₁)) (hN₁ _ (Nat.le_add_left N₁ (ψ₀ m)))).1
        have hprod_k : u (φ (ψ₀ m + N₁)) =
            ∏ i : Fin n, (Polynomial.X - Polynomial.C (v' (ψ₀ m) i)) := by
          have h1 := hkm.2.1.eq_prod_roots
          rw [hkm.1.leadingCoeff, Polynomial.C_1, one_mul, ← coe_sortedRootsAsc,
            Multiset.map_coe, Multiset.prod_coe] at h1
          have hlen : (sortedRootsAsc (u (φ (ψ₀ m + N₁)))).length = n := by
            rw [length_sortedRootsAsc_of_splits hkm.2.1, hkm.2.2]
          conv_lhs => rw [h1]
          rw [← Fin.prod_univ_getElem (sortedRootsAsc (u (φ (ψ₀ m + N₁))) |>.map
            fun r ↦ Polynomial.X - Polynomial.C r)]
          refine Finset.prod_equiv (finCongr (by simp [hlen])) (fun _ ↦ by simp) fun i _ ↦ ?_
          have hi : i.val < (sortedRootsAsc (u (φ (ψ₀ m + N₁)))).length := by
            simpa [List.length_map] using i.isLt
          simp [v', v, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
        rw [hprod_k, eval_prod_X_sub_C_fin]
      rw [tendsto_nhds_unique heval_u heval_u_prod, eval_prod_X_sub_C_fin]
    · refine List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_
      simp only [List.length_ofFn] at hi hj
      simp only [List.getElem_ofFn]
      have h1 := (continuous_apply ⟨i, hi⟩).tendsto w |>.comp hψ₀_tend
      have h2 := (continuous_apply ⟨j, hj⟩).tendsto w |>.comp hψ₀_tend
      refine le_of_tendsto_of_tendsto h1 h2 (Eventually.of_forall fun m ↦ ?_)
      have hkm := (hN₀ (φ (ψ₀ m + N₁)) (hN₁ _ (Nat.le_add_left N₁ (ψ₀ m)))).1
      have hlen : (sortedRootsAsc (u (φ (ψ₀ m + N₁)))).length = n := by
        rw [length_sortedRootsAsc_of_splits hkm.2.1, hkm.2.2]
      have hi' : i < (sortedRootsAsc (u (φ (ψ₀ m + N₁)))).length := by omega
      have hj' : j < (sortedRootsAsc (u (φ (ψ₀ m + N₁)))).length := by omega
      change (sortedRootsAsc (u (φ (ψ₀ m + N₁)))).getD i 0 ≤
        (sortedRootsAsc (u (φ (ψ₀ m + N₁)))).getD j 0
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
      exact sortedRootsAsc_monotone hi' hj' hij.le
  obtain ⟨_, _, w₁, _, hp_prod₁, _⟩ := hsubseq_conv id tendsto_id
  have hp_splits : p.Splits := by
    rw [hp_prod₁]
    exact Polynomial.Splits.prod fun _ _ ↦ Polynomial.Splits.X_sub_C _
  refine ⟨⟨hp_monic, hp_splits, hp_deg_eq⟩, fun i hi ↦ ?_⟩
  let w_target : Fin n → ℝ := fun idx ↦ (sortedRootsAsc p).getD idx.val 0
  have hv_tend : Tendsto v atTop (𝓝 w_target) := by
    refine tendsto_of_subseq_tendsto fun φ hφ ↦ ?_
    obtain ⟨ψ, _, w, hw_tend, hp_prod, hw_le⟩ := hsubseq_conv φ hφ
    have hw_roots : p.roots = (List.ofFn w : Multiset ℝ) := by
      rw [hp_prod, roots_prod_X_sub_C_fin]
    have hw_sort : sortedRootsAsc p = List.ofFn w :=
      sortedRootsAsc_eq_of_pairwise_le hw_le hw_roots.symm
    have hw_eq : w = w_target := by
      ext idx
      simp [w_target, hw_sort]
    exact ⟨ψ, hw_eq ▸ hw_tend⟩
  exact (continuous_apply ⟨i, hi⟩).tendsto w_target |>.comp hv_tend

/-- **Lemma 2.5(1) (`lemma:limit`)**: closure of $\overline{\mathbb{P}_n^q}(\mathbb{R}_{>0})$
under sequential limits of monic real-rooted polynomials. -/
theorem lemma_2_5_closedLogMesh {q : ℝ} (hq₀ : 0 < q) {n : ℕ}
    {u : ℕ → ℝ[X]} {p : ℝ[X]}
    (hu_monic : ∀ᶠ k in atTop, (u k).Monic)
    (hu_class : ∀ᶠ k in atTop, InLogMeshClass q (Set.Ioi 0) n (u k))
    (hp_deg : p.natDegree ≤ n)
    (hp_pos : ∀ r ∈ p.roots, 0 < r)
    (heval : ∀ x : ℝ, Tendsto (fun k ↦ (u k).eval x) atTop (𝓝 (p.eval x))) :
    InClosedLogMeshClass q (Set.Ioi 0) n p := by
  have hu_m : ∀ᶠ k in atTop, IsMonicRealRootedDeg n (u k) := by
    filter_upwards [hu_monic, hu_class] with k hm hc
    exact ⟨hm, hc.1.splits, hc.1.natDegree_eq⟩
  have hcoeff : ∀ j ≤ n, Tendsto (fun k ↦ (u k).coeff j) atTop (𝓝 (p.coeff j)) :=
    fun j _ ↦ tendsto_coeff_of_tendsto_eval n
      (hu_class.mono fun _ hc ↦ hc.1.natDegree_eq.le) hp_deg heval j
  obtain ⟨hp_m, hroots⟩ := tendsto_sortedRootsAsc_of_tendsto_coeff n hu_m hp_deg hcoeff
  rw [inClosedLogMeshClass_Ioi_iff_pairwise hq₀.le Set.Subset.rfl]
  refine ⟨⟨hp_m.1.ne_zero, hp_m.2.1, hp_m.2.2, hp_pos⟩, fun j hj ↦ ?_⟩
  have hlen_p : (sortedRootsAsc p).length = n := by
    rw [length_sortedRootsAsc_of_splits hp_m.2.1, hp_m.2.2]
  have hj0 : j < (sortedRootsAsc p).length := by omega
  have hj1 : j + 1 < n := by omega
  have h1 := hroots j (by omega)
  have h2 := hroots (j + 1) hj1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0, Option.getD_some] at h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h2
  refine le_of_tendsto_of_tendsto h1 (h2.const_mul q) ?_
  filter_upwards [hu_class] with k hk
  have hlen_k : (sortedRootsAsc (u k)).length = n := by
    rw [length_sortedRootsAsc_of_splits hk.1.splits, hk.1.natDegree_eq]
  have hk0 : j < (sortedRootsAsc (u k)).length := by omega
  have hk1 : j + 1 < (sortedRootsAsc (u k)).length := by omega
  have hpair := ((inLogMeshClass_Ioi_iff_pairwise hq₀ Set.Subset.rfl).mp hk).2 j hk1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk0, Option.getD_some,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk1, Option.getD_some]
  exact hpair.le

private lemma inLogMeshClass_Ioi_of_neg {q : ℝ} (hq₀ : 0 < q) {n : ℕ} {f : ℝ[X]}
    (hf : InLogMeshClass q (Set.Iio 0) n f) :
    InLogMeshClass q (Set.Ioi 0) n (f.comp (-Polynomial.X)) := by
  have hneg_eq : (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
  have hf0 : f.comp (-Polynomial.X) ≠ 0 := fun h0 ↦ hf.1.ne_zero <| by
    rw [hneg_eq] at h0
    exact (Polynomial.comp_C_mul_X_eq_zero_iff
      (mem_nonZeroDivisors_of_ne_zero (by norm_num : (-1 : ℝ) ≠ 0))).mp h0
  have hf_sp : (f.comp (-Polynomial.X)).Splits := by
    have hlin : ∀ L : List ℝ,
        ((L.map fun r ↦ Polynomial.X - Polynomial.C r).prod.comp (-Polynomial.X)).Splits := by
      intro L
      induction L with
      | nil => simp
      | cons r rs ih =>
        rw [List.map_cons, List.prod_cons, Polynomial.mul_comp, Polynomial.sub_comp,
          Polynomial.X_comp, Polynomial.C_comp]
        have hfac : (-Polynomial.X - Polynomial.C r : ℝ[X]) =
            Polynomial.C (-1 : ℝ) * (Polynomial.X - Polynomial.C (-r)) := by
          simp only [map_neg, map_one]; ring
        rw [hfac]
        exact ((Polynomial.Splits.C _).mul (Polynomial.Splits.X_sub_C _)).mul ih
    have hf_prod : f = Polynomial.C f.leadingCoeff *
        ((sortedRootsAsc f).map fun r ↦ Polynomial.X - Polynomial.C r).prod := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, coe_sortedRootsAsc]
      exact hf.1.splits.eq_prod_roots
    rw [hf_prod, Polynomial.mul_comp, Polynomial.C_comp]
    exact (Polynomial.Splits.C _).mul (hlin _)
  have hsort := sortedRootsAsc_comp_neg hf.1.splits
  have hdeg : (f.comp (-Polynomial.X)).natDegree = n := by
    rw [← length_sortedRootsAsc_of_splits hf_sp, hsort, List.length_map, List.length_reverse,
      length_sortedRootsAsc_of_splits hf.1.splits, hf.1.natDegree_eq]
  have hroots_pos : ∀ r ∈ (f.comp (-Polynomial.X)).roots, 0 < r := by
    intro r hr
    rcases List.mem_map.mp (hsort ▸ mem_sortedRootsAsc.mpr hr) with ⟨s, hs, rfl⟩
    exact neg_pos.mpr (hf.1.root_mem (mem_sortedRootsAsc.mp (List.mem_reverse.mp hs)))
  refine ⟨⟨hf0, hf_sp, hdeg, hroots_pos⟩, ?_⟩
  rw [logMesh_eq_logMeshPos_of_pos hroots_pos]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hcard : (f.comp (-Polynomial.X)).roots.card = 0 := by
      rw [← hf_sp.natDegree_eq_card_roots, hdeg]
    rw [logMeshPos_eq_zero_of_card_eq_zero hcard]; exact hq₀
  · have hneg : ∀ r ∈ f.roots, r < 0 := fun r hr ↦ hf.1.root_mem hr
    have h2 := hf.2
    rwa [logMesh_eq_logMeshPos_neg_of_neg (by rw [hf.1.natDegree_eq]; omega)
      hf.1.splits hneg] at h2

/-- **Lemma 2.5(1) (`lemma:limit`, negative-root branch)**: closure of
$\overline{\mathbb{P}_n^q}(\mathbb{R}_{<0})$ under sequential limits of monic real-rooted
polynomials whose limit polynomial has all roots strictly negative. -/
theorem lemma_2_5_closedLogMesh_Iio {q : ℝ} (hq₀ : 0 < q) {n : ℕ}
    {u : ℕ → ℝ[X]} {p : ℝ[X]}
    (hu_monic : ∀ᶠ k in atTop, (u k).Monic)
    (hu_class : ∀ᶠ k in atTop, InLogMeshClass q (Set.Iio 0) n (u k))
    (hp_deg : p.natDegree ≤ n)
    (hp_neg : ∀ r ∈ p.roots, r < 0)
    (heval : ∀ x : ℝ, Tendsto (fun k ↦ (u k).eval x) atTop (𝓝 (p.eval x))) :
    InClosedLogMeshClass q (Set.Iio 0) n p := by
  let c : ℝ := (-1 : ℝ) ^ n
  have hc : c ≠ 0 := pow_ne_zero n (by norm_num)
  let u' : ℕ → ℝ[X] := fun k ↦ Polynomial.C c * (u k).comp (-Polynomial.X)
  let p' : ℝ[X] := Polynomial.C c * p.comp (-Polynomial.X)
  have hu'_monic : ∀ᶠ k in atTop, (u' k).Monic := by
    filter_upwards [hu_monic, hu_class] with k hm hcl
    have hneg_eq : (-Polynomial.X : ℝ[X]) = Polynomial.C (-1 : ℝ) * Polynomial.X := by simp
    have hdeg_neg : (-Polynomial.X : ℝ[X]).natDegree = 1 := by
      rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]
    have hlc_neg : (-Polynomial.X : ℝ[X]).leadingCoeff = -1 := by
      rw [hneg_eq, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_X, mul_one]
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_comp (by rw [hdeg_neg]; omega), hm.leadingCoeff, one_mul,
      hlc_neg, hcl.1.natDegree_eq]
    simp only [c, ← mul_pow, neg_mul, one_mul, neg_neg, one_pow]
  have hu'_class : ∀ᶠ k in atTop, InLogMeshClass q (Set.Ioi 0) n (u' k) := by
    filter_upwards [hu_class] with k hk
    exact (inLogMeshClass_C_mul hc).mpr (inLogMeshClass_Ioi_of_neg hq₀ hk)
  have hp'_deg : p'.natDegree ≤ n := by
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X, mul_one]
    exact hp_deg
  have hp'_pos : ∀ r ∈ p'.roots, 0 < r := by
    intro r hr
    rw [Polynomial.roots_C_mul _ hc] at hr
    have hne : p.comp (-Polynomial.X) ≠ 0 := fun h0 ↦ by simp [h0] at hr
    have hp0 : p ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have hev : p.eval (-r) = 0 := by
      have := (Polynomial.mem_roots hne).mp hr
      simpa [Polynomial.eval_comp] using this
    exact neg_lt_zero.mp (hp_neg (-r) ((Polynomial.mem_roots hp0).mpr hev))
  have heval' : ∀ x : ℝ, Tendsto (fun k ↦ (u' k).eval x) atTop (𝓝 (p'.eval x)) := fun x ↦ by
    simpa [u', p', Polynomial.eval_comp] using (heval (-x)).const_mul c
  have hcl' : InClosedLogMeshClass q (Set.Ioi 0) n (p.comp (-Polynomial.X)) :=
    (inClosedLogMeshClass_C_mul hc).mp
      (lemma_2_5_closedLogMesh hq₀ hu'_monic hu'_class hp'_deg hp'_pos heval')
  have hcl := inClosedLogMeshClass_neg_of_Ioi hcl'
  have hinv : (p.comp (-Polynomial.X)).comp (-Polynomial.X) = p := by
    rw [Polynomial.comp_assoc, Polynomial.neg_comp, Polynomial.X_comp, neg_neg, Polynomial.comp_X]
  rwa [hinv] at hcl

/-- **Lemma 2.5(2) (`lemma:limit`)**: closure of strict interlacing $u_k \prec r$ under sequential
limits to weak interlacing $p \preccurlyeq r$. -/
theorem lemma_2_5_weakInterlaces {n : ℕ} {u : ℕ → ℝ[X]} {p r : ℝ[X]}
    (hu_monic : ∀ᶠ k in atTop, (u k).Monic)
    (hu_deg : ∀ᶠ k in atTop, (u k).natDegree = n)
    (hu_int : ∀ᶠ k in atTop, StrictInterlaces (u k) r)
    (hp_deg : p.natDegree ≤ n)
    (heval : ∀ x : ℝ, Tendsto (fun k ↦ (u k).eval x) atTop (𝓝 (p.eval x))) :
    WeakInterlaces p r := by
  have hu_m : ∀ᶠ k in atTop, IsMonicRealRootedDeg n (u k) := by
    filter_upwards [hu_monic, hu_deg, hu_int] with k hm hd hi
    exact ⟨hm, hi.splits_left, hd⟩
  have hcoeff : ∀ j ≤ n, Tendsto (fun k ↦ (u k).coeff j) atTop (𝓝 (p.coeff j)) :=
    fun j _ ↦ tendsto_coeff_of_tendsto_eval n (hu_deg.mono fun _ hd ↦ hd.le) hp_deg heval j
  obtain ⟨hp_m, hroots⟩ := tendsto_sortedRootsAsc_of_tendsto_coeff n hu_m hp_deg hcoeff
  have hlen_p : (sortedRootsAsc p).length = n := by
    rw [length_sortedRootsAsc_of_splits hp_m.2.1, hp_m.2.2]
  obtain ⟨k₀, hk₀_deg, hk₀_int⟩ := (hu_deg.and hu_int).exists
  have hdeg_r : r.natDegree = n ∨ r.natDegree + 1 = n := by
    simpa [hk₀_deg] using hk₀_int.2.2.2.2.1
  refine ⟨hp_m.1.ne_zero, hk₀_int.2.1, hp_m.2.1, hk₀_int.2.2.2.1, by rwa [hp_m.2.2],
    fun j hjp hjr ↦ ?_, fun j hjr hjp ↦ ?_⟩
  · have h1 := hroots j (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjp, Option.getD_some] at h1
    refine le_of_tendsto h1 ?_
    filter_upwards [hu_deg, hu_int] with k hkd hki
    have hlen_k : (sortedRootsAsc (u k)).length = n := by
      rw [length_sortedRootsAsc_of_splits hki.splits_left, hkd]
    have hkj : j < (sortedRootsAsc (u k)).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkj, Option.getD_some]
    exact (hki.2.2.2.2.2.1 j hkj hjr).le
  · have h1 := hroots (j + 1) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjp, Option.getD_some] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [hu_deg, hu_int] with k hkd hki
    have hlen_k : (sortedRootsAsc (u k)).length = n := by
      rw [length_sortedRootsAsc_of_splits hki.splits_left, hkd]
    have hkj : j + 1 < (sortedRootsAsc (u k)).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkj, Option.getD_some]
    exact (hki.2.2.2.2.2.2 j hjr hkj).le

/-- Two-sided sequential limit version of Lemma 2.5(2): if $u_k \prec v_k$ for large $k$ and
monic degree-$n$ $u_k \to p$, $v_k \to r$ pointwise, then $p \preccurlyeq r$. -/
theorem lemma_2_5_weakInterlaces_both {n : ℕ} {u v : ℕ → ℝ[X]} {p r : ℝ[X]}
    (hu_monic : ∀ᶠ k in atTop, (u k).Monic)
    (hv_monic : ∀ᶠ k in atTop, (v k).Monic)
    (hu_deg : ∀ᶠ k in atTop, (u k).natDegree = n)
    (hv_deg : ∀ᶠ k in atTop, (v k).natDegree = n)
    (hint : ∀ᶠ k in atTop, StrictInterlaces (u k) (v k))
    (hp_deg : p.natDegree ≤ n) (hr_deg : r.natDegree ≤ n)
    (heval_u : ∀ x : ℝ, Tendsto (fun k ↦ (u k).eval x) atTop (𝓝 (p.eval x)))
    (heval_v : ∀ x : ℝ, Tendsto (fun k ↦ (v k).eval x) atTop (𝓝 (r.eval x))) :
    WeakInterlaces p r := by
  have hu_m : ∀ᶠ k in atTop, IsMonicRealRootedDeg n (u k) := by
    filter_upwards [hu_monic, hu_deg, hint] with k hm hd hi
    exact ⟨hm, hi.splits_left, hd⟩
  have hv_m : ∀ᶠ k in atTop, IsMonicRealRootedDeg n (v k) := by
    filter_upwards [hv_monic, hv_deg, hint] with k hm hd hi
    exact ⟨hm, hi.splits_right, hd⟩
  have hcoeff_u : ∀ j ≤ n, Tendsto (fun k ↦ (u k).coeff j) atTop (𝓝 (p.coeff j)) :=
    fun j _ ↦ tendsto_coeff_of_tendsto_eval n (hu_deg.mono fun _ hd ↦ hd.le) hp_deg heval_u j
  have hcoeff_v : ∀ j ≤ n, Tendsto (fun k ↦ (v k).coeff j) atTop (𝓝 (r.coeff j)) :=
    fun j _ ↦ tendsto_coeff_of_tendsto_eval n (hv_deg.mono fun _ hd ↦ hd.le) hr_deg heval_v j
  obtain ⟨hp_m, hroots_p⟩ := tendsto_sortedRootsAsc_of_tendsto_coeff n hu_m hp_deg hcoeff_u
  obtain ⟨hr_m, hroots_r⟩ := tendsto_sortedRootsAsc_of_tendsto_coeff n hv_m hr_deg hcoeff_v
  have hlen_p : (sortedRootsAsc p).length = n := by
    rw [length_sortedRootsAsc_of_splits hp_m.2.1, hp_m.2.2]
  have hlen_r : (sortedRootsAsc r).length = n := by
    rw [length_sortedRootsAsc_of_splits hr_m.2.1, hr_m.2.2]
  refine ⟨hp_m.1.ne_zero, hr_m.1.ne_zero, hp_m.2.1, hr_m.2.1, Or.inl (by rw [hp_m.2.2, hr_m.2.2]),
    fun j hjp hjr ↦ ?_, fun j hjr hjp ↦ ?_⟩
  · have h1 := hroots_p j (by omega)
    have h2 := hroots_r j (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjp, Option.getD_some] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr, Option.getD_some] at h2
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hu_deg, hv_deg, hint] with k hdu hdv hki
    have hlu : (sortedRootsAsc (u k)).length = n := by
      rw [length_sortedRootsAsc_of_splits hki.splits_left, hdu]
    have hlv : (sortedRootsAsc (v k)).length = n := by
      rw [length_sortedRootsAsc_of_splits hki.splits_right, hdv]
    have hku : j < (sortedRootsAsc (u k)).length := by omega
    have hkv : j < (sortedRootsAsc (v k)).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hku, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkv, Option.getD_some]
    exact (hki.2.2.2.2.2.1 j hku hkv).le
  · have h1 := hroots_r j (by omega)
    have h2 := hroots_p (j + 1) (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjr, Option.getD_some] at h1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjp, Option.getD_some] at h2
    refine le_of_tendsto_of_tendsto h1 h2 ?_
    filter_upwards [hu_deg, hv_deg, hint] with k hdu hdv hki
    have hlu : (sortedRootsAsc (u k)).length = n := by
      rw [length_sortedRootsAsc_of_splits hki.splits_left, hdu]
    have hlv : (sortedRootsAsc (v k)).length = n := by
      rw [length_sortedRootsAsc_of_splits hki.splits_right, hdv]
    have hkv : j < (sortedRootsAsc (v k)).length := by omega
    have hku : j + 1 < (sortedRootsAsc (u k)).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkv, Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hku, Option.getD_some]
    exact (hki.2.2.2.2.2.2 j hkv hku).le

private lemma tendsto_inv_add_one_nhdsWithin_zero :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun k ↦ div_pos zero_lt_one (by positivity)⟩

/-- Right-hand limit $t \to 0^+$ version of Lemma 2.5(1) without requiring monicity of `P t`. -/
theorem tendsto_nhdsWithin_closedLogMesh {q : ℝ} (hq₀ : 0 < q) {n : ℕ}
    {P : ℝ → ℝ[X]} {P₀ : ℝ[X]}
    (hP_class : ∀ᶠ t in 𝓝[>] (0 : ℝ), InLogMeshClass q (Set.Ioi 0) n (P t))
    (hP₀_ne : P₀ ≠ 0) (hP₀_deg : P₀.natDegree = n)
    (hP₀_pos : ∀ r ∈ P₀.roots, 0 < r)
    (hcoeff : ∀ j ≤ n, Tendsto (fun t ↦ (P t).coeff j) (𝓝[>] (0 : ℝ)) (𝓝 (P₀.coeff j))) :
    InClosedLogMeshClass q (Set.Ioi 0) n P₀ := by
  let t : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have ht_tend : Tendsto t atTop (𝓝[>] (0 : ℝ)) := tendsto_inv_add_one_nhdsWithin_zero
  have hlc_tend : Tendsto (fun k ↦ (P (t k)).leadingCoeff) atTop (𝓝 P₀.leadingCoeff) := by
    have h1 : Tendsto (fun k ↦ (P (t k)).coeff n) atTop (𝓝 (P₀.coeff n)) :=
      (hcoeff n le_rfl).comp ht_tend
    rw [Polynomial.leadingCoeff, hP₀_deg]
    refine h1.congr' ?_
    filter_upwards [ht_tend.eventually hP_class] with k hk
    rw [Polynomial.leadingCoeff, hk.1.natDegree_eq]
  have hlc_ne : P₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀_ne
  let u : ℕ → ℝ[X] := fun k ↦ Polynomial.C ((P (t k)).leadingCoeff⁻¹) * P (t k)
  let p : ℝ[X] := Polynomial.C (P₀.leadingCoeff⁻¹) * P₀
  have hu_monic : ∀ᶠ k in atTop, (u k).Monic := by
    filter_upwards [ht_tend.eventually hP_class] with k hk
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hk.1.ne_zero)]
  have hu_class : ∀ᶠ k in atTop, InLogMeshClass q (Set.Ioi 0) n (u k) := by
    filter_upwards [ht_tend.eventually hP_class] with k hk
    exact (inLogMeshClass_C_mul
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hk.1.ne_zero))).mpr hk
  have hp_deg : p.natDegree ≤ n := (Polynomial.natDegree_C_mul_le _ _).trans hP₀_deg.le
  have hp_pos : ∀ r ∈ p.roots, 0 < r := by
    intro r hr
    rw [Polynomial.roots_C_mul _ (inv_ne_zero hlc_ne)] at hr
    exact hP₀_pos r hr
  have heval : ∀ x : ℝ, Tendsto (fun k ↦ (u k).eval x) atTop (𝓝 (p.eval x)) := by
    intro x
    have hsum : ∀ q : ℝ[X], q.natDegree ≤ n →
        q.eval x = ∑ j ∈ Finset.range (n + 1), q.coeff j * x ^ j := fun q hq ↦
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq) x
    have hP_eval : Tendsto (fun k ↦ (P (t k)).eval x) atTop (𝓝 (P₀.eval x)) := by
      rw [hsum P₀ hP₀_deg.le]
      refine (tendsto_finsetSum _ fun j hj ↦
        ((hcoeff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).comp
          ht_tend).mul_const _).congr' ?_
      filter_upwards [ht_tend.eventually hP_class] with k hk
      exact (hsum _ hk.1.natDegree_eq.le).symm
    simpa [u, p] using (hlc_tend.inv₀ hlc_ne).mul hP_eval
  exact (inClosedLogMeshClass_C_mul (inv_ne_zero hlc_ne)).mp
    (lemma_2_5_closedLogMesh hq₀ hu_monic hu_class hp_deg hp_pos heval)

/-- Two-sided right-hand limit $t \to 0^+$ version of Lemma 2.5(2) without monicity. -/
theorem tendsto_nhdsWithin_weakInterlaces_both {n : ℕ} {P Q : ℝ → ℝ[X]} {P₀ Q₀ : ℝ[X]}
    (hP_deg : ∀ᶠ t in 𝓝[>] (0 : ℝ), (P t).natDegree = n)
    (hQ_deg : ∀ᶠ t in 𝓝[>] (0 : ℝ), (Q t).natDegree = n)
    (hPQ_int : ∀ᶠ t in 𝓝[>] (0 : ℝ), StrictInterlaces (P t) (Q t))
    (hP₀_ne : P₀ ≠ 0) (hP₀_deg : P₀.natDegree = n)
    (hQ₀_ne : Q₀ ≠ 0) (hQ₀_deg : Q₀.natDegree = n)
    (hcoeff_P : ∀ j ≤ n, Tendsto (fun t ↦ (P t).coeff j) (𝓝[>] (0 : ℝ)) (𝓝 (P₀.coeff j)))
    (hcoeff_Q : ∀ j ≤ n, Tendsto (fun t ↦ (Q t).coeff j) (𝓝[>] (0 : ℝ)) (𝓝 (Q₀.coeff j))) :
    WeakInterlaces P₀ Q₀ := by
  let t : ℕ → ℝ := fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)
  have ht_tend : Tendsto t atTop (𝓝[>] (0 : ℝ)) := tendsto_inv_add_one_nhdsWithin_zero
  have hlcP_tend : Tendsto (fun k ↦ (P (t k)).leadingCoeff) atTop (𝓝 P₀.leadingCoeff) := by
    have h1 : Tendsto (fun k ↦ (P (t k)).coeff n) atTop (𝓝 (P₀.coeff n)) :=
      (hcoeff_P n le_rfl).comp ht_tend
    rw [Polynomial.leadingCoeff, hP₀_deg]
    refine h1.congr' ?_
    filter_upwards [ht_tend.eventually hP_deg] with k hk
    rw [Polynomial.leadingCoeff, hk]
  have hlcQ_tend : Tendsto (fun k ↦ (Q (t k)).leadingCoeff) atTop (𝓝 Q₀.leadingCoeff) := by
    have h1 : Tendsto (fun k ↦ (Q (t k)).coeff n) atTop (𝓝 (Q₀.coeff n)) :=
      (hcoeff_Q n le_rfl).comp ht_tend
    rw [Polynomial.leadingCoeff, hQ₀_deg]
    refine h1.congr' ?_
    filter_upwards [ht_tend.eventually hQ_deg] with k hk
    rw [Polynomial.leadingCoeff, hk]
  have hlcP_ne : P₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP₀_ne
  have hlcQ_ne : Q₀.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ₀_ne
  let u : ℕ → ℝ[X] := fun k ↦ Polynomial.C ((P (t k)).leadingCoeff⁻¹) * P (t k)
  let v : ℕ → ℝ[X] := fun k ↦ Polynomial.C ((Q (t k)).leadingCoeff⁻¹) * Q (t k)
  let p : ℝ[X] := Polynomial.C (P₀.leadingCoeff⁻¹) * P₀
  let r : ℝ[X] := Polynomial.C (Q₀.leadingCoeff⁻¹) * Q₀
  have hu_monic : ∀ᶠ k in atTop, (u k).Monic := by
    filter_upwards [ht_tend.eventually hPQ_int] with k hk
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hk.ne_zero_left)]
  have hv_monic : ∀ᶠ k in atTop, (v k).Monic := by
    filter_upwards [ht_tend.eventually hPQ_int] with k hk
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hk.ne_zero_right)]
  have hu_deg : ∀ᶠ k in atTop, (u k).natDegree = n := by
    filter_upwards [ht_tend.eventually hP_deg, ht_tend.eventually hPQ_int] with k hd hi
    rw [Polynomial.natDegree_C_mul
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hi.ne_zero_left)), hd]
  have hv_deg : ∀ᶠ k in atTop, (v k).natDegree = n := by
    filter_upwards [ht_tend.eventually hQ_deg, ht_tend.eventually hPQ_int] with k hd hi
    rw [Polynomial.natDegree_C_mul
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hi.ne_zero_right)), hd]
  have hint : ∀ᶠ k in atTop, StrictInterlaces (u k) (v k) := by
    filter_upwards [ht_tend.eventually hPQ_int] with k hi
    exact (hi.C_mul_left
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hi.ne_zero_left))).C_mul_right
      (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hi.ne_zero_right))
  have hp_deg : p.natDegree ≤ n := (Polynomial.natDegree_C_mul_le _ _).trans hP₀_deg.le
  have hr_deg : r.natDegree ≤ n := (Polynomial.natDegree_C_mul_le _ _).trans hQ₀_deg.le
  have heval_u : ∀ x : ℝ, Tendsto (fun k ↦ (u k).eval x) atTop (𝓝 (p.eval x)) := by
    intro x
    have hsum : ∀ q : ℝ[X], q.natDegree ≤ n →
        q.eval x = ∑ j ∈ Finset.range (n + 1), q.coeff j * x ^ j := fun q hq ↦
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq) x
    have hP_eval : Tendsto (fun k ↦ (P (t k)).eval x) atTop (𝓝 (P₀.eval x)) := by
      rw [hsum P₀ hP₀_deg.le]
      refine (tendsto_finsetSum _ fun j hj ↦
        ((hcoeff_P j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).comp
          ht_tend).mul_const _).congr' ?_
      filter_upwards [ht_tend.eventually hP_deg] with k hk
      exact (hsum _ hk.le).symm
    simpa [u, p] using (hlcP_tend.inv₀ hlcP_ne).mul hP_eval
  have heval_v : ∀ x : ℝ, Tendsto (fun k ↦ (v k).eval x) atTop (𝓝 (r.eval x)) := by
    intro x
    have hsum : ∀ q : ℝ[X], q.natDegree ≤ n →
        q.eval x = ∑ j ∈ Finset.range (n + 1), q.coeff j * x ^ j := fun q hq ↦
      Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq) x
    have hQ_eval : Tendsto (fun k ↦ (Q (t k)).eval x) atTop (𝓝 (Q₀.eval x)) := by
      rw [hsum Q₀ hQ₀_deg.le]
      refine (tendsto_finsetSum _ fun j hj ↦
        ((hcoeff_Q j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).comp
          ht_tend).mul_const _).congr' ?_
      filter_upwards [ht_tend.eventually hQ_deg] with k hk
      exact (hsum _ hk.le).symm
    simpa [v, r] using (hlcQ_tend.inv₀ hlcQ_ne).mul hQ_eval
  have hw := lemma_2_5_weakInterlaces_both hu_monic hv_monic hu_deg hv_deg hint hp_deg hr_deg
    heval_u heval_v
  have hback_P : Polynomial.C P₀.leadingCoeff * p = P₀ := by
    rw [show p = Polynomial.C P₀.leadingCoeff⁻¹ * P₀ from rfl, ← mul_assoc, ← Polynomial.C_mul,
      mul_inv_cancel₀ hlcP_ne, Polynomial.C_1, one_mul]
  have hback_Q : Polynomial.C Q₀.leadingCoeff * r = Q₀ := by
    rw [show r = Polynomial.C Q₀.leadingCoeff⁻¹ * Q₀ from rfl, ← mul_assoc, ← Polynomial.C_mul,
      mul_inv_cancel₀ hlcQ_ne, Polynomial.C_1, one_mul]
  rw [← hback_P, ← hback_Q]
  exact (hw.C_mul_left hlcP_ne).C_mul_right hlcQ_ne

end LimitStability

end Papers.arxiv_2506_05492
