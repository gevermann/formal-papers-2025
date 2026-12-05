module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael de la Salle, "Random walk on
   hyperbolic groups and proper powers", arXiv:2508.05438v1, https://arxiv.org/abs/2508.05438v1.
   Original paper copyright (c) 2025 Mikael de la Salle, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Group.AcylindricalOrbit
public import Papers.arxiv_2508_05438.ConjugacyLengths

/-!
# Proper-Power Conjugacy Lengths and Hyperbolic Dichotomy (Lemma 2.3 and BH III.Γ.3.15)

This module formalizes Equation `(2)` (`\label{eq:length_of_powers_of_h}`), Lemma 2.3
(`\label{lem:power_conjugacy_class}`), and the Bridson–Haefliger Proposition III.$\Gamma$.3.15
power-growth bounds used in the proof of Theorem 0.1 of de la Salle's paper `arXiv:2508.05438`:

- `Papers.arxiv_2508_05438.cayleyWordLength_pow_bounds_of_minimal`: Equation `(2.1)`,
  $|h|_S + |h^{d-2}|_S + |h|_S \le |h^d|_S + 8\delta$ whenever $|h|_S = |C| \ge 16\delta$ and
  $d \ge 2$, together with linear lower growth $|h^d|_S \ge (12d + 4)\delta$.
- `Papers.arxiv_2508_05438.exists_conj_pow_decomp_le`: Lemma 2.3
  (`\label{lem:power_conjugacy_class}`), decomposing every $x \in C^d$ ($|C| \ge 16\delta$,
  $d \ge 2$) as $x = g h^d g^{-1}$ with $|h|_S = |C|$ and
  $|g|_S + |h|_S + |h^{d-2}|_S + |h|_S + |g^{-1}|_S \le |x|_S + 34\delta$.
- `Papers.arxiv_2508_05438.conjLength_pow_ge_of_large`: $|C^d| \ge d$ whenever
  $|C| \ge 16\delta$ and $d \ge 2$.
- `Papers.arxiv_2508_05438.conjLength_pow_dichotomy_of_isHyperbolic` and
  `Papers.arxiv_2508_05438.exists_card_small_conjClass_pows_le`: Bridson–Haefliger
  Proposition III.$\Gamma$.3.15 via acylindricity of finite Cayley graphs, showing that every
  conjugacy class $C$ either has finitely many powers $\{C^d \mid d \in \mathbb{N}\}$ or linear
  growth $|C^d| \ge K d$ ($K > 0$), so the number of power classes $C^d$ ($|C| < 16\delta$,
  $d \ge 2$) intersecting the $n$-ball is $O(n)$.

## Source correspondence

- `RW_hyperbolic.tex` (`arXiv:2508.05438`):
  - `\label{eq:length_of_powers_of_h}` (`cayleyWordLength_pow_bounds_of_minimal`)
  - `\label{lem:power_conjugacy_class}` (`exists_conj_pow_decomp_le`)
  - Bridson–Haefliger Proposition III.$\Gamma$.3.15 (`conjLength_pow_dichotomy_of_isHyperbolic`,
    `conjLength_pow_ge_of_large`, `exists_card_small_conjClass_pows_le`)
-/

public section

namespace Papers.arxiv_2508_05438

open Finset Metric Set TauCeti

section PowerLocalGeodesic

variable {G : Type*} [Group G]

private lemma isGeodesicSegment_smul_left {S : Set G} [Fact (SimpleGraph.mulCayley S).Connected]
    (g : G) {x y : (SimpleGraph.mulCayley S).toUnitMetricGraph.Point}
    {γ : ℝ → (SimpleGraph.mulCayley S).toUnitMetricGraph.Point}
    (hγ : IsGeodesicSegment γ x y) :
    IsGeodesicSegment (fun s ↦ g • γ s) (g • x) (g • y) where
  source := by rw [hγ.source]
  target := by rw [hγ.target]
  dist_eq u hu v hv := by
    rw [dist_smul, dist_smul, hγ.dist_eq u hu v hv]

private lemma isGeodesicSegment_reverse' {X : Type*} [PseudoMetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment γ x y) :
    IsGeodesicSegment (fun s ↦ γ (1 - s)) y x where
  source := by simpa using hγ.target
  target := by simpa using hγ.source
  dist_eq u hu v hv := by
    have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hv' : 1 - v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    rw [hγ.dist_eq _ hu' _ hv', dist_comm x y,
      show (1 - u) - (1 - v) = -(u - v) by ring, abs_neg]

/-- Construct the $d$-fold concatenated local geodesic $c : [0, d k] \to X$ from $1$ to $h^d$
along a minimal-length generator word of $h \in C$ ($|h|_S = |C| = k \ge 3$, $d \ge 1$). -/
private lemma exists_power_localGeodesic {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    [Fact (SimpleGraph.mulCayley S).Connected]
    {C : ConjClasses G} {h : G} (hh_mem : h ∈ C.carrier)
    (hh_len : Group.cayleyWordLength S h = conjLength S C)
    (hk : 3 ≤ conjLength S C) {d : ℕ} (hd : 1 ≤ d) :
    ∃ (c : ℝ → (SimpleGraph.mulCayley S).toUnitMetricGraph.Point),
      c 0 = .vertex 1 ∧
      c ((d * conjLength S C : ℕ) : ℝ) = .vertex (h ^ d) ∧
      (∀ q ≤ d, c ((q * conjLength S C : ℕ) : ℝ) = .vertex (h ^ q)) ∧
      IsLocalGeodesic ((conjLength S C : ℝ) - 2) c ((d * conjLength S C : ℕ) : ℝ) ∧
      ∀ t ∈ Icc (0 : ℝ) ((d * conjLength S C : ℕ) : ℝ),
        ∃ (q : ℕ) (u : G),
          dist (c t) (.vertex (h ^ q * u)) ≤ 1 / 2 ∧
          u⁻¹ * h * u ∈ C.carrier ∧
          Group.cayleyWordLength S (u⁻¹ * h * u) = conjLength S C := by
  set k : ℕ := conjLength S C
  have hk_pos : 0 < k := by omega
  obtain ⟨l, hl⟩ := exists_finWord_of_cayleyWordLength_le hS hh_len.le
  let pref : ∀ r : ℕ, G := fun r ↦
    finWordProd (fun j : Fin (r % k) ↦ (l ⟨j.1, lt_trans j.2 (Nat.mod_lt r hk_pos)⟩).1)
  have hpref_zero : ∀ r : ℕ, r % k = 0 → pref r = 1 := fun r hr ↦ by
    dsimp only [pref]
    rw [finWordProd_def]
    have hnil : List.ofFn (fun j : Fin (r % k) ↦
        (l ⟨j.1, lt_trans j.2 (Nat.mod_lt r hk_pos)⟩).1) = [] :=
      List.eq_nil_of_length_eq_zero (by simp [hr])
    rw [hnil]
    rfl
  let w : ℕ → G := fun r ↦ h ^ (r / k) * pref r
  have hw0 : w 0 = 1 := by simp [w, hpref_zero 0 (Nat.zero_mod k)]
  have hw_mul : ∀ q : ℕ, w (q * k) = h ^ q := fun q ↦ by
    dsimp only [w]
    rw [Nat.mul_div_cancel q hk_pos, hpref_zero (q * k) (Nat.mul_mod_left q k), mul_one]
  have hw_step : ∀ r : ℕ, w (r + 1) = w r * (l ⟨r % k, Nat.mod_lt r hk_pos⟩).1 := by
    intro r
    have hr_mod : r % k < k := Nat.mod_lt r hk_pos
    have hr_div_mod : k * (r / k) + r % k = r := Nat.div_add_mod r k
    by_cases hlt : r % k + 1 < k
    · have hdiv : (r + 1) / k = r / k := by
        have h1 : r + 1 = (r % k + 1) + k * (r / k) := by omega
        rw [h1, Nat.add_mul_div_left _ _ hk_pos, Nat.div_eq_of_lt hlt, zero_add]
      have hmod : (r + 1) % k = r % k + 1 := by
        have h1 : r + 1 = (r % k + 1) + k * (r / k) := by omega
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      dsimp only [w, pref]
      rw [hdiv, mul_assoc]
      congr 1
      have hlist : List.ofFn (fun j : Fin ((r + 1) % k) ↦
            (l ⟨j.1, lt_trans j.2 (Nat.mod_lt (r + 1) hk_pos)⟩).1) =
          List.ofFn (fun j : Fin (r % k + 1) ↦ (l ⟨j.1, by omega⟩).1) :=
        List.ext_getElem (by simp [hmod]) fun j hj1 hj2 ↦ by simp only [List.getElem_ofFn]
      have hsucc := finWordProd_succ (fun j : Fin (r % k + 1) ↦ (l ⟨j.1, by omega⟩).1)
      simp only [Fin.val_castSucc, Fin.val_last] at hsucc
      rw [finWordProd_def, hlist, ← finWordProd_def]
      exact hsucc
    · have hmod_eq : r % k + 1 = k := by omega
      have hdiv : (r + 1) / k = r / k + 1 := by
        have h1 : r + 1 = k * (r / k + 1) := by nlinarith
        rw [h1, Nat.mul_div_right _ hk_pos]
      have hmod : (r + 1) % k = 0 := by
        have h1 : r + 1 = k * (r / k + 1) := by nlinarith
        rw [h1, Nat.mul_mod_right]
      dsimp only [w]
      rw [hdiv, hpref_zero (r + 1) hmod, mul_one, pow_succ, mul_assoc]
      congr 1
      have hlist : List.ofFn (fun j : Fin k ↦ (l j).1) =
          List.ofFn (fun j : Fin (r % k + 1) ↦ (l ⟨j.1, by omega⟩).1) :=
        List.ext_getElem (by simp [hmod_eq]) fun j hj1 hj2 ↦ by simp only [List.getElem_ofFn]
      have hsucc := finWordProd_succ (fun j : Fin (r % k + 1) ↦ (l ⟨j.1, by omega⟩).1)
      simp only [Fin.val_castSucc, Fin.val_last] at hsucc
      rw [← hl, finWordProd_def, hlist, ← finWordProd_def]
      exact hsucc
  have hw_add : ∀ i n : ℕ, w (i + n) =
      w i * finWordProd (fun t : Fin n ↦ (l ⟨(i + t.1) % k, Nat.mod_lt _ hk_pos⟩).1) := by
    intro i n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← Nat.add_assoc, hw_step, ih, mul_assoc]
      congr 1
      exact (finWordProd_succ
        (fun t : Fin (n + 1) ↦ (l ⟨(i + t.1) % k, Nat.mod_lt _ hk_pos⟩).1)).symm
  have hw_add_k : ∀ i : ℕ, w (i + k) = w i * ((pref i)⁻¹ * h * pref i) := by
    intro i
    dsimp only [w]
    have hdiv : (i + k) / k = i / k + 1 := Nat.add_div_right i hk_pos
    have hmod : (i + k) % k = i % k := Nat.add_mod_right i k
    have hpref_eq : pref (i + k) = pref i := by
      dsimp only [pref]
      rw [finWordProd_def, finWordProd_def]
      congr 1
      exact List.ext_getElem (by simp [hmod]) fun j hj1 hj2 ↦ by simp only [List.getElem_ofFn]
    rw [hdiv, hpref_eq, pow_succ]
    group
  have hconj_mem : ∀ r : ℕ, (pref r)⁻¹ * h * pref r ∈ C.carrier := fun r ↦ by
    rw [ConjClasses.mem_carrier_iff_mk_eq] at hh_mem ⊢
    rw [← hh_mem, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    exact ⟨pref r, by group⟩
  have hconj_len : ∀ r : ℕ, Group.cayleyWordLength S ((pref r)⁻¹ * h * pref r) = k := by
    intro r
    have hge : k ≤ Group.cayleyWordLength S ((pref r)⁻¹ * h * pref r) :=
      conjLength_le_cayleyWordLength S (hconj_mem r)
    have hrm : r % k ≤ k := (Nat.mod_lt r hk_pos).le
    set u := pref r
    set v_suf := finWordProd (fun j : Fin (k - r % k) ↦ (l ⟨r % k + j.1, by omega⟩).1)
    have huv : u * v_suf = h := by
      rw [← hl]
      exact finWordProd_prefix_mul_suffix hrm (fun j ↦ (l j).1)
    have hvu : u⁻¹ * h * u = v_suf * u := by rw [← huv]; group
    have hlu : Group.cayleyWordLength S u ≤ r % k :=
      cayleyWordLength_finWordProd_le hS (fun j : Fin (r % k) ↦ l ⟨j.1, by omega⟩)
    have hlv : Group.cayleyWordLength S v_suf ≤ k - r % k :=
      cayleyWordLength_finWordProd_le hS (fun j : Fin (k - r % k) ↦ l ⟨r % k + j.1, by omega⟩)
    have hle : Group.cayleyWordLength S (u⁻¹ * h * u) ≤ k := by
      rw [hvu]; exact (hS.cayleyWordLength_mul_le v_suf u).trans (by omega)
    omega
  let X := (SimpleGraph.mulCayley S).toUnitMetricGraph.Point
  let v : ℕ → X := fun r ↦ .vertex (w r)
  have hviso_le : ∀ i j : ℕ, i ≤ j → j - i ≤ k → dist (v i) (v j) = ((j - i : ℕ) : ℝ) := by
    intro i j hij hdiff
    have hle_ij : Group.cayleyWordLength S ((w i)⁻¹ * w j) ≤ j - i := by
      have h1 := hw_add i (j - i)
      rw [Nat.add_sub_of_le hij] at h1
      rw [h1, inv_mul_cancel_left]
      exact cayleyWordLength_finWordProd_le hS
        (fun t : Fin (j - i) ↦ l ⟨(i + t.1) % k, Nat.mod_lt _ hk_pos⟩)
    have hle_jk : Group.cayleyWordLength S ((w j)⁻¹ * w (i + k)) ≤ k - (j - i) := by
      have h1 := hw_add j (k - (j - i))
      have hidx : j + (k - (j - i)) = i + k := by omega
      rw [hidx] at h1
      rw [h1, inv_mul_cancel_left]
      exact cayleyWordLength_finWordProd_le hS
        (fun t : Fin (k - (j - i)) ↦ l ⟨(j + t.1) % k, Nat.mod_lt _ hk_pos⟩)
    have heq_ik : Group.cayleyWordLength S ((w i)⁻¹ * w (i + k)) = k := by
      rw [hw_add_k i, inv_mul_cancel_left]
      exact hconj_len i
    have htri : k ≤ Group.cayleyWordLength S ((w i)⁻¹ * w j) +
        Group.cayleyWordLength S ((w j)⁻¹ * w (i + k)) := by
      conv_lhs => rw [← heq_ik]
      have hmul : (w i)⁻¹ * w (i + k) = ((w i)⁻¹ * w j) * ((w j)⁻¹ * w (i + k)) := by group
      conv_lhs => rw [hmul]
      exact hS.cayleyWordLength_mul_le _ _
    have heq_ij : Group.cayleyWordLength S ((w i)⁻¹ * w j) = j - i := by omega
    dsimp only [v]
    rw [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex, hS.dist_mulCayley_eq_cayleyWordDist,
      Group.cayleyWordDist_def, heq_ij]
  have hstep : ∀ i < d * k, dist (v i) (v (i + 1)) = 1 := fun i _ ↦ by
    have h1 := hviso_le i (i + 1) (Nat.le_succ i) (by omega)
    simp only [Nat.add_sub_cancel_left, Nat.cast_one] at h1
    exact h1
  have hdk_pos : 1 ≤ d * k := Nat.mul_pos hd hk_pos
  obtain ⟨c, hc0, hcm, hci, _, hnear, hdist⟩ := exists_edgeChainCurve hdk_pos hstep
  have hviso_all : ∀ i ≤ d * k, ∀ j ≤ d * k,
      (i : ℤ) - (j : ℤ) ≤ (k : ℤ) → (j : ℤ) - (i : ℤ) ≤ (k : ℤ) →
      dist (v i) (v j) = |(i : ℝ) - (j : ℝ)| := by
    intro i _ j _ h1 h2
    rcases le_total i j with hij | hji
    · rw [hviso_le i j hij (by omega), Nat.cast_sub hij, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hij))]
    · rw [dist_comm, hviso_le j i hji (by omega), Nat.cast_sub hji,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji))]
  have hloc : IsLocalGeodesic ((k : ℝ) - 2) c ((d * k : ℕ) : ℝ) := by
    refine ⟨Nat.cast_nonneg _, ?_, ?_⟩
    · have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    · exact hdist (by omega) hviso_all
  refine ⟨c, by rw [hc0]; simp [v, hw0], by rw [hcm]; simp [v, hw_mul d],
    fun q hq ↦ by rw [hci (q * k) (Nat.mul_le_mul_right k hq)]; simp [v, hw_mul q],
    hloc, fun t ht ↦ ?_⟩
  obtain ⟨r, _, hr_near⟩ := hnear t ht
  exact ⟨r / k, pref r, hr_near, hconj_mem r, hconj_len r⟩

/-- One-step power subadditivity: if $|h|_S = |C| \ge 16\delta$ ($\delta \ge 2$) and $d \ge 2$,
then $|h|_S + |h^{d-1}|_S \le |h^d|_S + 4\delta$. -/
theorem cayleyWordLength_add_pow_sub_one_le {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    [Fact (SimpleGraph.mulCayley S).Connected]
    {δ : ℝ} (hδ : IsHyperbolicConst (SimpleGraph.mulCayley S).toUnitMetricGraph.Point δ)
    (hδ2 : 2 ≤ δ) {C : ConjClasses G} (hC : 16 * δ ≤ (conjLength S C : ℝ))
    {h : G} (hh_mem : h ∈ C.carrier) (hh_len : Group.cayleyWordLength S h = conjLength S C)
    {d : ℕ} (hd : 2 ≤ d) :
    (Group.cayleyWordLength S h : ℝ) + (Group.cayleyWordLength S (h ^ (d - 1)) : ℝ) ≤
      (Group.cayleyWordLength S (h ^ d) : ℝ) + 4 * δ := by
  let X := (SimpleGraph.mulCayley S).toUnitMetricGraph.Point
  set k := conjLength S C
  have hk3 : 3 ≤ k := by
    have : (3 : ℝ) < (k : ℝ) := by linarith
    exact (Nat.cast_lt.mp this).le
  obtain ⟨c, hc0, hcm, hcq, hloc, _⟩ :=
    exists_power_localGeodesic hS hh_mem hh_len hk3 (d := d) (by omega)
  obtain ⟨γ, hγ⟩ := IsGeodesicSpace.exists_isGeodesicSegment (c 0) (c ((d * k : ℕ) : ℝ))
  have hk_gt : 8 * δ < (k : ℝ) - 2 := by linarith
  have ht_mem : ((1 * k : ℕ) : ℝ) ∈ Icc (0 : ℝ) ((d * k : ℕ) : ℝ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mul_le_mul_right k (by omega : 1 ≤ d)⟩
  obtain ⟨u, hu, hdu⟩ := localGeodesic_dist_to_geodesic_le hδ.isRipsHyperbolic hk_gt hloc hγ
    ((1 * k : ℕ) : ℝ) ht_mem
  rw [hcq 1 (by omega), pow_one] at hdu
  rw [hc0, hcm] at hγ
  have hsum_γ : dist (.vertex (1 : G) : X) (γ u) + dist (γ u) (.vertex (h ^ d)) =
      dist (.vertex (1 : G) : X) (.vertex (h ^ d)) := by
    rw [hγ.dist_source_apply hu, hγ.dist_apply_target hu]; ring
  have htri1 := dist_triangle (.vertex (1 : G) : X) (γ u) (.vertex h)
  have htri2 := dist_triangle (.vertex h : X) (γ u) (.vertex (h ^ d))
  have hhd_eq : dist (.vertex h : X) (.vertex (h ^ d)) =
      (Group.cayleyWordLength S (h ^ (d - 1)) : ℝ) := by
    rw [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex, hS.dist_mulCayley_eq_cayleyWordDist,
      Group.cayleyWordDist_def]
    congr 2
    have hd1 : d = 1 + (d - 1) := by omega
    conv_lhs => rw [hd1, pow_add, pow_one]
    group
  simp only [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
    hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_one_left] at hsum_γ htri1
  rw [hhd_eq] at htri2
  linarith [dist_comm (.vertex h : X) (γ u)]

/-- **Equation `(2)` (`\label{eq:length_of_powers_of_h}`)**: if $|h|_S = |C| \ge 16\delta$
($\delta \ge 2$) and $d \ge 2$, then $|h|_S + |h^{d-2}|_S + |h|_S \le |h^d|_S + 8\delta$. -/
theorem cayleyWordLength_pow_bounds_of_minimal {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    [Fact (SimpleGraph.mulCayley S).Connected]
    {δ : ℝ} (hδ : IsHyperbolicConst (SimpleGraph.mulCayley S).toUnitMetricGraph.Point δ)
    (hδ2 : 2 ≤ δ) {C : ConjClasses G} (hC : 16 * δ ≤ (conjLength S C : ℝ))
    {h : G} (hh_mem : h ∈ C.carrier) (hh_len : Group.cayleyWordLength S h = conjLength S C)
    {d : ℕ} (hd : 2 ≤ d) :
    (Group.cayleyWordLength S h : ℝ) + (Group.cayleyWordLength S (h ^ (d - 2)) : ℝ) +
        (Group.cayleyWordLength S h : ℝ) ≤
      (Group.cayleyWordLength S (h ^ d) : ℝ) + 8 * δ := by
  have h1 := cayleyWordLength_add_pow_sub_one_le hS hδ hδ2 hC hh_mem hh_len hd
  by_cases hd2 : d = 2
  · subst hd2
    simp only [Nat.sub_self, pow_zero, Group.cayleyWordLength_one, Nat.cast_zero, add_zero]
    simp only [Nat.reduceSub, pow_one] at h1
    linarith [hδ.nonneg]
  · have hd3 : 2 ≤ d - 1 := by omega
    have h2 := cayleyWordLength_add_pow_sub_one_le hS hδ hδ2 hC hh_mem hh_len hd3
    have hsub : d - 1 - 1 = d - 2 := by omega
    rw [hsub] at h2
    linarith

/-- Linear lower bound on word lengths of powers of a minimal representative $h \in C$ with
$|C| \ge 16\delta$: $|h^d|_S \ge (12 d + 4) \delta$ for all $d \ge 1$. -/
theorem cayleyWordLength_pow_ge_linear {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    [Fact (SimpleGraph.mulCayley S).Connected]
    {δ : ℝ} (hδ : IsHyperbolicConst (SimpleGraph.mulCayley S).toUnitMetricGraph.Point δ)
    (hδ2 : 2 ≤ δ) {C : ConjClasses G} (hC : 16 * δ ≤ (conjLength S C : ℝ))
    {h : G} (hh_mem : h ∈ C.carrier) (hh_len : Group.cayleyWordLength S h = conjLength S C)
    {d : ℕ} (hd : 1 ≤ d) :
    (12 * (d : ℝ) + 4) * δ ≤ (Group.cayleyWordLength S (h ^ d) : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction m with
  | zero =>
    simp only [add_zero, pow_one, Nat.cast_one, mul_one]
    rw [hh_len]
    linarith
  | succ m ih =>
    have hstep := cayleyWordLength_add_pow_sub_one_le hS hδ hδ2 hC hh_mem hh_len
      (d := 1 + (m + 1)) (by omega)
    have hsub : 1 + (m + 1) - 1 = 1 + m := by omega
    rw [hsub] at hstep
    have hih := ih (by omega)
    have hh_ge : 16 * δ ≤ (Group.cayleyWordLength S h : ℝ) := by rw [hh_len]; exact hC
    push_cast at hih ⊢
    linarith

/-- **Lemma 2.3 (`\label{lem:power_conjugacy_class}`)**: if $|C| \ge 16\delta$ ($\delta \ge 2$)
and $d \ge 2$, then every $x \in C^d$ decomposes as $x = g h^d g^{-1}$ with $h \in C$ of minimal
length $|h|_S = |C|$ satisfying both $|g|_S + |h^d|_S + |g^{-1}|_S \le |x|_S + 26\delta$ and
$|g|_S + |h|_S + |h^{d-2}|_S + |h|_S + |g^{-1}|_S \le |x|_S + 34\delta$. -/
theorem exists_conj_pow_decomp_le {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    [Fact (SimpleGraph.mulCayley S).Connected]
    {δ : ℝ} (hδ : IsHyperbolicConst (SimpleGraph.mulCayley S).toUnitMetricGraph.Point δ)
    (hδ2 : 2 ≤ δ) {C : ConjClasses G} (hC : 16 * δ ≤ (conjLength S C : ℝ))
    {d : ℕ} (hd : 2 ≤ d) {x : G} (hx : x ∈ (C ^ d).carrier) :
    ∃ (g h : G), h ∈ C.carrier ∧ Group.cayleyWordLength S h = conjLength S C ∧
      x = g * h ^ d * g⁻¹ ∧
      (Group.cayleyWordLength S g : ℝ) + (Group.cayleyWordLength S (h ^ d) : ℝ) +
          (Group.cayleyWordLength S g⁻¹ : ℝ) ≤ (Group.cayleyWordLength S x : ℝ) + 26 * δ ∧
      (Group.cayleyWordLength S g : ℝ) + (Group.cayleyWordLength S h : ℝ) +
          (Group.cayleyWordLength S (h ^ (d - 2)) : ℝ) + (Group.cayleyWordLength S h : ℝ) +
          (Group.cayleyWordLength S g⁻¹ : ℝ) ≤ (Group.cayleyWordLength S x : ℝ) + 34 * δ := by
  let X := (SimpleGraph.mulCayley S).toUnitMetricGraph.Point
  set k := conjLength S C
  have hk3 : 3 ≤ k := by
    have : (3 : ℝ) < (k : ℝ) := by linarith
    exact (Nat.cast_lt.mp this).le
  let L_set : Set ℕ :=
    {m : ℕ | ∃ (g h : G), h ∈ C.carrier ∧ Group.cayleyWordLength S h = k ∧
      x = g * h ^ d * g⁻¹ ∧ Group.cayleyWordLength S g = m}
  have hL_ne : L_set.Nonempty := by
    obtain ⟨h₀, hh₀_mem, hh₀_len⟩ := exists_mem_conjClasses_cayleyWordLength_eq S C
    have hpow_mem : h₀ ^ d ∈ (C ^ d).carrier := ConjClasses.mem_pow_iff.mpr ⟨h₀, hh₀_mem, rfl⟩
    have hsame : ConjClasses.mk (h₀ ^ d) = ConjClasses.mk x :=
      (ConjClasses.mem_carrier_iff_mk_eq.mp hpow_mem).trans
        (ConjClasses.mem_carrier_iff_mk_eq.mp hx).symm
    obtain ⟨g, hgx⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hsame)
    exact ⟨Group.cayleyWordLength S g, g, h₀, hh₀_mem, hh₀_len, hgx.symm, rfl⟩
  obtain ⟨g, h, hh_mem, hh_len, hxhg, hg_min⟩ := Nat.sInf_mem hL_ne
  have hg_le : ∀ (g' h' : G), h' ∈ C.carrier → Group.cayleyWordLength S h' = k →
      x = g' * h' ^ d * g'⁻¹ → Group.cayleyWordLength S g ≤ Group.cayleyWordLength S g' :=
    fun g' h' hh' hl' hx' ↦ by
      rw [hg_min]
      exact Nat.sInf_le ⟨g', h', hh', hl', hx', rfl⟩
  have heq2 := cayleyWordLength_pow_bounds_of_minimal hS hδ hδ2 hC hh_mem hh_len hd
  obtain ⟨c, hc0, hcm, _, hloc, hc_near⟩ :=
    exists_power_localGeodesic hS hh_mem hh_len hk3 (d := d) (by omega)
  obtain ⟨γ₀, hγ₀⟩ := IsGeodesicSpace.exists_isGeodesicSegment (c 0) (c ((d * k : ℕ) : ℝ))
  have hk_gt : 8 * δ < (k : ℝ) - 2 := by linarith
  have hγ₀_near := geodesic_dist_to_localGeodesic_le hδ.isRipsHyperbolic hk_gt hloc hγ₀
  rw [hc0, hcm] at hγ₀
  let γ : ℝ → X := fun s ↦ g • γ₀ s
  have hγ : IsGeodesicSegment γ (.vertex g) (.vertex (g * h ^ d)) := by
    have h1 := isGeodesicSegment_smul_left g hγ₀
    simpa [γ, SimpleGraph.smul_mulCayley_vertex] using h1
  have hγ_approx : ∀ s ∈ Icc (0 : ℝ) 1, ∃ (q : ℕ) (u : G),
      dist (γ s) (.vertex (g * (h ^ q * u))) ≤ 3 * δ + 1 / 2 ∧
      u⁻¹ * h * u ∈ C.carrier ∧ Group.cayleyWordLength S (u⁻¹ * h * u) = k := by
    intro s hs
    obtain ⟨t, ht, hdt⟩ := hγ₀_near s hs
    obtain ⟨q, u, hdu, hu_mem, hu_len⟩ := hc_near t ht
    refine ⟨q, u, ?_, hu_mem, hu_len⟩
    have hsmul : dist (γ s) (.vertex (g * (h ^ q * u))) =
        dist (γ₀ s) (.vertex (h ^ q * u)) := by
      dsimp only [γ]
      rw [← SimpleGraph.smul_mulCayley_vertex S g (h ^ q * u), dist_smul]
    rw [hsmul]
    linarith [dist_triangle (γ₀ s) (c t) (.vertex (h ^ q * u))]
  have hgp1 : gromovProduct (.vertex g : X) (.vertex 1) (.vertex (g * h ^ d)) ≤ 6 * δ := by
    by_contra hgt
    push Not at hgt
    obtain ⟨s, hs, hds⟩ := exists_point_on_geodesic_dist_source_le_of_gromovProduct_gt
      hδ (by linarith) hgt hγ
    obtain ⟨q, u, happrox, hu_mem, hu_len⟩ := hγ_approx s hs
    let g' : G := g * (h ^ q * u)
    let h' : G := u⁻¹ * h * u
    have hx_eq : x = g' * h' ^ d * g'⁻¹ := by
      have hh'_pow : h' ^ d = u⁻¹ * h ^ d * u := by
        dsimp only [h']
        simpa [inv_inv] using conj_pow (a := u⁻¹) (b := h) (i := d)
      dsimp only [g']
      rw [hh'_pow, hxhg]
      have hcomm : h ^ q * h ^ d = h ^ d * h ^ q := by rw [← pow_add, ← pow_add, add_comm]
      calc g * h ^ d * g⁻¹ = g * (h ^ d * h ^ q) * (h ^ q)⁻¹ * g⁻¹ := by group
        _ = g * (h ^ q * h ^ d) * (h ^ q)⁻¹ * g⁻¹ := by rw [hcomm]
        _ = g * (h ^ q * u) * (u⁻¹ * h ^ d * u) * (g * (h ^ q * u))⁻¹ := by group
    have hlen_g' : (Group.cayleyWordLength S g' : ℝ) < (Group.cayleyWordLength S g : ℝ) := by
      have htri := dist_triangle (.vertex (1 : G) : X) (γ s) (.vertex g')
      simp only [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
        hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_one_left] at htri hds
      linarith
    have hg'_nat : Group.cayleyWordLength S g' < Group.cayleyWordLength S g :=
      Nat.cast_lt.mp hlen_g'
    have hmin := hg_le g' h' hu_mem hu_len hx_eq
    omega
  have hgp2 : gromovProduct (.vertex (g * h ^ d) : X) (.vertex x) (.vertex g) ≤ 6 * δ := by
    by_contra hgt
    push Not at hgt
    have hγrev := isGeodesicSegment_reverse' hγ
    obtain ⟨s, hs, hds⟩ := exists_point_on_geodesic_dist_source_le_of_gromovProduct_gt
      hδ (by linarith) hgt hγrev
    have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    obtain ⟨q, u, happrox, hu_mem, hu_len⟩ := hγ_approx (1 - s) hs'
    let g'' : G := g * h ^ ((q : ℤ) - (d : ℤ)) * u
    let h'' : G := u⁻¹ * h * u
    have hx_eq : x = g'' * h'' ^ d * g''⁻¹ := by
      have hh''_pow : h'' ^ d = u⁻¹ * h ^ d * u := by
        dsimp only [h'']
        simpa [inv_inv] using conj_pow (a := u⁻¹) (b := h) (i := d)
      have hzpow : h ^ ((q : ℤ) - (d : ℤ)) * h ^ d * (h ^ ((q : ℤ) - (d : ℤ)))⁻¹ = h ^ d := by
        rw [← zpow_natCast h d, ← zpow_add, ← zpow_neg, ← zpow_add]
        congr 1; ring
      dsimp only [g'']
      rw [hh''_pow, hxhg]
      calc g * h ^ d * g⁻¹
          = g * (h ^ ((q : ℤ) - (d : ℤ)) * h ^ d * (h ^ ((q : ℤ) - (d : ℤ)))⁻¹) * g⁻¹ := by
            rw [hzpow]
        _ = g * h ^ ((q : ℤ) - (d : ℤ)) * u * (u⁻¹ * h ^ d * u) *
              (g * h ^ ((q : ℤ) - (d : ℤ)) * u)⁻¹ := by group
    have hdist_x_pt : dist (.vertex x : X) (.vertex (g * (h ^ q * u))) =
        (Group.cayleyWordLength S g'' : ℝ) := by
      rw [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex, hS.dist_mulCayley_eq_cayleyWordDist,
        Group.cayleyWordDist_def]
      congr 2
      rw [hxhg]
      have hz : (h ^ d)⁻¹ * h ^ q = h ^ ((q : ℤ) - (d : ℤ)) := by
        rw [← zpow_natCast h d, ← zpow_natCast h q, ← zpow_neg, ← zpow_add]
        congr 1; ring
      dsimp only [g'']
      calc (g * h ^ d * g⁻¹)⁻¹ * (g * (h ^ q * u))
          = g * ((h ^ d)⁻¹ * h ^ q) * u := by group
        _ = g * h ^ ((q : ℤ) - (d : ℤ)) * u := by rw [hz]
    have hdist_x_ghd : dist (.vertex x : X) (.vertex (g * h ^ d)) =
        (Group.cayleyWordLength S g : ℝ) := by
      rw [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex, hS.dist_mulCayley_eq_cayleyWordDist,
        Group.cayleyWordDist_def, show x⁻¹ * (g * h ^ d) = g by rw [hxhg]; group]
    have hlen_g'' : (Group.cayleyWordLength S g'' : ℝ) < (Group.cayleyWordLength S g : ℝ) := by
      have htri := dist_triangle (.vertex x : X) (γ (1 - s)) (.vertex (g * (h ^ q * u)))
      rw [hdist_x_pt] at htri
      rw [hdist_x_ghd] at hds
      linarith
    have hg''_nat : Group.cayleyWordLength S g'' < Group.cayleyWordLength S g :=
      Nat.cast_lt.mp hlen_g''
    have hmin := hg_le g'' h'' hu_mem hu_len hx_eq
    omega
  have hhd_ge : 2 * (6 * δ) + δ < (Group.cayleyWordLength S (h ^ d) : ℝ) := by
    have hlin := cayleyWordLength_pow_ge_linear hS hδ hδ2 hC hh_mem hh_len (by omega : 1 ≤ d)
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [hδ.nonneg]
  have hlem12 := dist_add_dist_add_dist_le_of_gromovProduct hδ.gromovProduct_le
    (x := (.vertex (1 : G) : X)) (y := .vertex g) (z := .vertex (g * h ^ d)) (w := .vertex x)
    (α := 6 * δ) hgp1
    (by rw [gromovProduct_comm]; exact hgp2)
    (by
      simp only [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
        hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_def, inv_mul_cancel_left]
      exact hhd_ge)
  simp only [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
    hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_def, inv_one, one_mul,
    inv_mul_cancel_left] at hlem12
  have hx_last : Group.cayleyWordLength S ((g * h ^ d)⁻¹ * x) = Group.cayleyWordLength S g⁻¹ := by
    rw [hxhg]; congr 1; group
  rw [hx_last] at hlem12
  refine ⟨g, h, hh_mem, hh_len, hxhg, by linarith, by linarith⟩

/-- For any conjugacy class $C$ with $|C| \ge 16\delta$ ($\delta \ge 2$) and any $d \ge 2$,
$|C^d| \ge d$. -/
theorem conjLength_pow_ge_of_large {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    [Fact (SimpleGraph.mulCayley S).Connected]
    {δ : ℝ} (hδ : IsHyperbolicConst (SimpleGraph.mulCayley S).toUnitMetricGraph.Point δ)
    (hδ2 : 2 ≤ δ) {C : ConjClasses G} (hC : 16 * δ ≤ (conjLength S C : ℝ))
    {d : ℕ} (hd : 2 ≤ d) :
    d ≤ conjLength S (C ^ d) := by
  obtain ⟨x, hx_mem, hx_len⟩ := exists_mem_conjClasses_cayleyWordLength_eq S (C ^ d)
  obtain ⟨g, h, hh_mem, hh_len, _, h26, _⟩ :=
    exists_conj_pow_decomp_le hS hδ hδ2 hC hd hx_mem
  have hlin := cayleyWordLength_pow_ge_linear hS hδ hδ2 hC hh_mem hh_len (by omega : 1 ≤ d)
  have hreal : (d : ℝ) ≤ (conjLength S (C ^ d) : ℝ) := by
    rw [← hx_len]
    have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hg_nn : (0 : ℝ) ≤ (Group.cayleyWordLength S g : ℝ) := Nat.cast_nonneg _
    have hginv_nn : (0 : ℝ) ≤ (Group.cayleyWordLength S g⁻¹ : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact Nat.cast_le.mp hreal

end PowerLocalGeodesic

section HyperbolicPowerDichotomy

variable {G : Type*} [Group G]

private lemma isAcylindrical_mulCayley_congr {S₁ S₂ : Set G} (h : S₁ = S₂)
    [Fact (SimpleGraph.mulCayley S₁).Connected] [Fact (SimpleGraph.mulCayley S₂).Connected]
    (hA : MulAction.IsAcylindrical G (SimpleGraph.mulCayley S₁).toUnitMetricGraph.Point) :
    MulAction.IsAcylindrical G (SimpleGraph.mulCayley S₂).toUnitMetricGraph.Point := by
  subst h
  exact hA

/-- **Bridson–Haefliger Proposition III.$\Gamma$.3.15**: in a Gromov-hyperbolic group with finite
symmetric generating set $S$, every conjugacy class $C$ either has finitely many powers
$\{C^d \mid d \in \mathbb{N}\}$ or linear minimal-length growth $|C^d| \ge K d$ ($K > 0$). -/
theorem conjLength_pow_dichotomy_of_isHyperbolic {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    [Fact (SimpleGraph.mulCayley S).Connected]
    [Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point]
    (C : ConjClasses G) :
    (Set.range fun d : ℕ ↦ C ^ d).Finite ∨
      ∃ K : ℝ, 0 < K ∧ ∀ d : ℕ, K * (d : ℝ) ≤ (conjLength S (C ^ d) : ℝ) := by
  let X := (SimpleGraph.mulCayley S).toUnitMetricGraph.Point
  have : Finite S := hS.finite.to_subtype
  let P : Group.Generators G S := Group.Generators.ofSet hS.2.2.2
  have hrange : Set.range P.val = S := Subtype.range_coe
  have hAcyl : MulAction.IsAcylindrical G X := by
    have : Fact (SimpleGraph.mulCayley (Set.range P.val)).Connected :=
      ⟨SimpleGraph.mulCayley_connected_iff.mpr P.closure_eq_top⟩
    exact isAcylindrical_mulCayley_congr hrange P.isAcylindrical_mulCayley_of_finite
  obtain ⟨h, rfl⟩ := ConjClasses.exists_rep C
  rcases hAcyl.isBounded_orbit_or_isLoxodromic (.vertex (1 : G) : X) h with hbdd | hlox
  · left
    rw [Metric.isBounded_iff_subset_closedBall (.vertex (1 : G) : X)] at hbdd
    obtain ⟨R, hR⟩ := hbdd
    let B : ℕ := ⌊max R 0⌋₊
    have hsub : (Set.range fun d : ℕ ↦ (ConjClasses.mk h) ^ d) ⊆
        ConjClasses.mk '' Group.cayleyBall S B := by
      rintro _ ⟨d, rfl⟩
      refine ⟨h ^ d, ?_, by dsimp only; rw [ConjClasses.mk_pow]⟩
      have hmem_orb : (h ^ d) • (.vertex (1 : G) : X) ∈
          MulAction.orbit (Subgroup.zpowers h) (.vertex (1 : G) : X) :=
        ⟨⟨h ^ d, Subgroup.npow_mem_zpowers h d⟩, rfl⟩
      have hdist_le : dist ((h ^ d) • (.vertex (1 : G) : X)) (.vertex (1 : G) : X) ≤ R :=
        Metric.mem_closedBall.mp (hR hmem_orb)
      rw [SimpleGraph.smul_mulCayley_vertex, mul_one, dist_comm,
        SimpleGraph.dist_toUnitMetricGraph_vertex_vertex, hS.dist_mulCayley_eq_cayleyWordDist,
        Group.cayleyWordDist_one_left] at hdist_le
      have hlen_B : Group.cayleyWordLength S (h ^ d) ≤ B :=
        Nat.le_floor (hdist_le.trans (le_max_left R 0))
      exact hS.cayleyWordLength_le_iff.mp hlen_B
    exact ((Group.finite_cayleyBall hS.finite B).image ConjClasses.mk).subset hsub
  · right
    let K : ℝ := MulAction.stableTranslationLength (.vertex (1 : G) : X) h
    have hK_pos : 0 < K := hlox.stableTranslationLength_pos (.vertex (1 : G) : X)
    refine ⟨K, hK_pos, fun d ↦ ?_⟩
    obtain ⟨y, hy_mem, hy_len⟩ :=
      exists_mem_conjClasses_cayleyWordLength_eq S ((ConjClasses.mk h) ^ d)
    have hsame : ConjClasses.mk (h ^ d) = ConjClasses.mk y := by
      rw [← ConjClasses.mk_pow]
      exact (ConjClasses.mem_carrier_iff_mk_eq.mp hy_mem).symm
    obtain ⟨g, hgy⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hsame)
    have htrans := MulAction.mul_stableTranslationLength_le_dist_pow (.vertex g⁻¹ : X) h d
    rw [MulAction.stableTranslationLength_indep_basepoint (.vertex g⁻¹ : X) (.vertex (1 : G) : X) h]
      at htrans
    have hdist_eq : dist (.vertex g⁻¹ : X) ((h ^ d) • (.vertex g⁻¹ : X)) =
        (Group.cayleyWordLength S y : ℝ) := by
      rw [SimpleGraph.smul_mulCayley_vertex, SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
        hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_def, inv_inv, ← mul_assoc, hgy]
    rw [hdist_eq, hy_len] at htrans
    linarith

/-- Linear upper bound on the number of conjugacy classes of the form $C^d$ ($|C| < 16\delta$,
$d \ge 2$) that intersect the Cayley $n$-ball (i.e., have $|C^d| \le n$). -/
theorem exists_card_small_conjClass_pows_le {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    [Fact (SimpleGraph.mulCayley S).Connected]
    [Metric.IsGromovHyperbolic (SimpleGraph.mulCayley S).toUnitMetricGraph.Point]
    (δ : ℝ) :
    ∃ M : ℕ, ∀ n : ℕ,
      let S_n : Set (ConjClasses G) :=
        {D : ConjClasses G | conjLength S D ≤ n ∧
          ∃ C : ConjClasses G, (conjLength S C : ℝ) < 16 * δ ∧ ∃ d : ℕ, 2 ≤ d ∧ D = C ^ d}
      S_n.Finite ∧ S_n.ncard ≤ M * (n + 1) := by
  classical
  let R : ℕ := ⌈max (16 * δ) 0⌉₊
  let smallSet : Set (ConjClasses G) := ConjClasses.mk '' Group.cayleyBall S R
  have hsmall_fin : smallSet.Finite := (Group.finite_cayleyBall hS.finite R).image ConjClasses.mk
  have hmem_small : ∀ C : ConjClasses G, (conjLength S C : ℝ) < 16 * δ → C ∈ smallSet := by
    intro C hC
    obtain ⟨h, hh_mem, hh_len⟩ := exists_mem_conjClasses_cayleyWordLength_eq S C
    have hlen_R : Group.cayleyWordLength S h ≤ R := by
      rw [hh_len]
      have h1 : (conjLength S C : ℝ) ≤ max (16 * δ) 0 := hC.le.trans (le_max_left _ _)
      exact Nat.cast_le.mp (h1.trans (Nat.le_ceil _))
    exact ⟨h, hS.cayleyWordLength_le_iff.mp hlen_R, ConjClasses.mem_carrier_iff_mk_eq.mp hh_mem⟩
  have hper_C : ∀ C : ConjClasses G, ∃ m_C : ℕ, ∀ n : ℕ,
      ({D : ConjClasses G | conjLength S D ≤ n ∧ ∃ d : ℕ, 2 ≤ d ∧ D = C ^ d}).Finite ∧
      ({D : ConjClasses G | conjLength S D ≤ n ∧ ∃ d : ℕ, 2 ≤ d ∧ D = C ^ d}).ncard ≤
        m_C * (n + 1) := by
    intro C
    rcases conjLength_pow_dichotomy_of_isHyperbolic hS C with hfin | ⟨K, hK_pos, hK_bound⟩
    · refine ⟨hfin.toFinset.card, fun n ↦ ?_⟩
      have hsub : {D : ConjClasses G | conjLength S D ≤ n ∧ ∃ d : ℕ, 2 ≤ d ∧ D = C ^ d} ⊆
          Set.range fun d : ℕ ↦ C ^ d := by
        rintro D ⟨_, d, _, rfl⟩; exact ⟨d, rfl⟩
      refine ⟨hfin.subset hsub, ?_⟩
      have h1 := Set.ncard_le_ncard hsub hfin
      rw [← hfin.coe_toFinset, Set.ncard_coe_finset] at h1
      exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
    · refine ⟨⌈K⁻¹⌉₊ + 1, fun n ↦ ?_⟩
      let m_n : ℕ := (⌈K⁻¹⌉₊ + 1) * (n + 1)
      have hsub : {D : ConjClasses G | conjLength S D ≤ n ∧ ∃ d : ℕ, 2 ≤ d ∧ D = C ^ d} ⊆
          (fun d : ℕ ↦ C ^ d) '' (Finset.range m_n : Set ℕ) := by
        rintro D ⟨hD_le, d, _, rfl⟩
        refine ⟨d, ?_, rfl⟩
        rw [Finset.mem_coe, Finset.mem_range]
        have hd_real : (d : ℝ) ≤ K⁻¹ * (n : ℝ) := by
          have h1 := hK_bound d
          have h2 : (conjLength S (C ^ d) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hD_le
          have h3 : K * (d : ℝ) ≤ (n : ℝ) := h1.trans h2
          calc (d : ℝ) = K⁻¹ * (K * (d : ℝ)) := by rw [inv_mul_cancel_left₀ hK_pos.ne']
            _ ≤ K⁻¹ * (n : ℝ) := mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hK_pos.le)
        have hlt_real : (d : ℝ) < (m_n : ℝ) := by
          have hceil : K⁻¹ ≤ (⌈K⁻¹⌉₊ : ℝ) := Nat.le_ceil K⁻¹
          have hK_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          have hmn_cast : (m_n : ℝ) = ((⌈K⁻¹⌉₊ : ℝ) + 1) * ((n : ℝ) + 1) := by
            dsimp only [m_n]; push_cast; ring
          rw [hmn_cast]
          nlinarith
        exact Nat.cast_lt.mp hlt_real
      have himg_fin : ((fun d : ℕ ↦ C ^ d) '' (Finset.range m_n : Set ℕ)).Finite :=
        (Finset.range m_n).finite_toSet.image _
      refine ⟨himg_fin.subset hsub, ?_⟩
      calc ({D : ConjClasses G | conjLength S D ≤ n ∧ ∃ d : ℕ, 2 ≤ d ∧ D = C ^ d}).ncard
          ≤ ((fun d : ℕ ↦ C ^ d) '' (Finset.range m_n : Set ℕ)).ncard :=
            Set.ncard_le_ncard hsub himg_fin
        _ ≤ (Finset.range m_n : Set ℕ).ncard := Set.ncard_image_le (Finset.range m_n).finite_toSet
        _ = m_n := by rw [Set.ncard_coe_finset, Finset.card_range]
  choose m_of hm_of using hper_C
  refine ⟨∑ C ∈ hsmall_fin.toFinset, m_of C, fun n ↦ ?_⟩
  let A : ConjClasses G → Set (ConjClasses G) := fun C ↦
    {D : ConjClasses G | conjLength S D ≤ n ∧ ∃ d : ℕ, 2 ≤ d ∧ D = C ^ d}
  have hsub_union : {D : ConjClasses G | conjLength S D ≤ n ∧
      ∃ C : ConjClasses G, (conjLength S C : ℝ) < 16 * δ ∧ ∃ d : ℕ, 2 ≤ d ∧ D = C ^ d} ⊆
      ⋃ C ∈ hsmall_fin.toFinset, A C := by
    rintro D ⟨hD_le, C, hC_lt, d, hd, rfl⟩
    exact Set.mem_biUnion (hsmall_fin.mem_toFinset.mpr (hmem_small C hC_lt)) ⟨hD_le, d, hd, rfl⟩
  have hunion_fin : (⋃ C ∈ hsmall_fin.toFinset, A C).Finite :=
    hsmall_fin.toFinset.finite_toSet.biUnion fun C _ ↦ (hm_of C n).1
  refine ⟨hunion_fin.subset hsub_union, ?_⟩
  have hle_union := Set.ncard_le_ncard hsub_union hunion_fin
  have hbiUnion_le : ∀ s : Finset (ConjClasses G),
      (⋃ C ∈ s, A C).ncard ≤ ∑ C ∈ s, (A C).ncard := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  calc ({D : ConjClasses G | conjLength S D ≤ n ∧
          ∃ C : ConjClasses G, (conjLength S C : ℝ) < 16 * δ ∧ ∃ d : ℕ, 2 ≤ d ∧ D = C ^ d}).ncard
      ≤ (⋃ C ∈ hsmall_fin.toFinset, A C).ncard := hle_union
    _ ≤ ∑ C ∈ hsmall_fin.toFinset, (A C).ncard := hbiUnion_le hsmall_fin.toFinset
    _ ≤ ∑ C ∈ hsmall_fin.toFinset, m_of C * (n + 1) :=
        Finset.sum_le_sum fun C _ ↦ (hm_of C n).2
    _ = (∑ C ∈ hsmall_fin.toFinset, m_of C) * (n + 1) := (Finset.sum_mul ..).symm

end HyperbolicPowerDichotomy

end Papers.arxiv_2508_05438
