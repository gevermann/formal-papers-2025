module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Huixi Li, and Zihan Zhang,
   "Note on a conjecture of Sárközy on special sequences", arXiv:2509.25025,
   https://arxiv.org/abs/2509.25025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25025.Hegyvari
public import Papers.arxiv_2509_25025.RuzsaSumset

/-!
# Optimality of Hegyvári's Beatty-Avoiding Density

This module formalizes the main theorem of `arXiv:2509.25025` (*Note on a conjecture of Sárközy on
special sequences* by Yuchen Ding, Huixi Li, and Zihan Zhang) showing that every positive-integer
set `A` with upper natural density `> 1 / k - 1 / (k * α)` yields infinitely many `k`-fold
polynomial sums in the Beatty sequence `{⌊n * α⌋ | n ∈ ℕ}`, the `k = 2` Hegyvári specialization,
and the resulting `IsGreatest` optimality theorems for both asymptotic and upper natural densities.

## Main declarations

* `Papers.«arxiv-2509.25025».infinitely_many_poly_sum_eq_beatty`: main theorem establishing
  infinitely many `k`-fold polynomial values in `{⌊n * α⌋ | n ∈ ℕ}` whenever
  `1 / k - 1 / (k * α) < Dynamics.upperNaturalDensity A`.
* `Papers.«arxiv-2509.25025».hegyvari_k_two`: Hegyvári's `k = 2` special case.
* `Papers.«arxiv-2509.25025».isGreatest_density_avoiding_beatty`: `IsGreatest` optimality of
  `1 / k - 1 / (k * α)` for asymptotic natural density among Beatty-avoiding sequences.
* `Papers.«arxiv-2509.25025».isGreatest_upperNaturalDensity_avoiding_beatty`: `IsGreatest`
  optimality of `1 / k - 1 / (k * α)` for upper natural density among Beatty-avoiding sequences.
* `Papers.«arxiv-2509.25025».infinitely_many_poly_sum_eq_beatty_witness`: unconditional concrete
  non-vacuity witness at `α = √2`, `k = 2`, `f(X) = X^2`, and `A = {n : ℕ | 0 < n}`.

## Source correspondence

Corresponds to `Sarkozy-conjecture-DLZ.tex` (`arXiv:2509.25025`):

* `\label{thm1}`: `Papers.«arxiv-2509.25025».infinitely_many_poly_sum_eq_beatty`.
* `\label{eq-1-2}`: `Papers.«arxiv-2509.25025».hegyvari_k_two`.
* `\label{hegyvari}`: `Papers.«arxiv-2509.25025».isGreatest_density_avoiding_beatty` and
  `Papers.«arxiv-2509.25025».isGreatest_upperNaturalDensity_avoiding_beatty`.

## Formalization notes

Two discrepancies in the source text are addressed in the formalized statements and proofs (with
counterexample witnesses in `Papers.«arxiv-2509.25025».ErrataWitnesses`):

1. `\label{thm1}` (and `\label{eq-1-2}`, `\label{hegyvari}`) describes $f(x)$ in prose as a
   "polynomial with positive integer coefficients", which allows degree-$0$ constants such as
   $f = 1$ (for which the conclusion fails) and excludes $f(X) = X^2$ if read strictly on all
   degrees; we formalize this hypothesis as `1 ≤ f.natDegree` and `∀ i, 0 ≤ f.coeff i`.
2. In the proof of `\label{thm1}` (`\label{eq:new-1}`), the source deduces a *finite* cover of
   `A_α ⊆ (0, 1)` by open intervals of total measure `< 1 / k - 1 / (k * α) + ε` directly from
   Lebesgue outer measure, whereas outer measure in general yields only a *countable* open cover
   (witnessed by `(0, 1) ∩ ℚ`). We replace this step by taking the compact closure
   `K := closure 𝒜_α ⊆ UnitAddCircle`: by continuity of `k`-fold addition and closedness of `ℬᶜ`,
   no `k`-tuple in `K` sums into `ℬ`, so `exists_fin_sum_mem_unitAddCircle_of_isOpen` yields
   `MeasureTheory.volume.real K ≤ 1 / k - 1 / (k * α)`. Outer regularity gives an open superset
   `U ⊇ K` of volume `< 1 / k - 1 / (k * α) + ε`, and compactness of `K` extracts a finite cover by
   open arcs inside `U` whose pullback to `(0, 1)` is a finite union of intervals compatible with
   Weyl's theorem.
-/

public section

namespace Papers.arxiv_2509_25025

private lemma sum_poly_eval_avoid_beatty_of_gt {α : ℝ} {k : ℕ} (hk : 2 ≤ k)
    {f : Polynomial ℤ} (hf_deg : 1 ≤ f.natDegree) (hf_nonneg : ∀ i, 0 ≤ f.coeff i)
    {A : Set ℕ} (hA_pos : ∀ a ∈ A, 0 < a) (M : ℤ)
    (hM : ∀ m ∈ {m : ℤ | ∃ a : Fin k → ℕ, (∀ i, a i ∈ A) ∧ m = ∑ i, f.eval (a i : ℤ)} ∩
      Set.range (fun n : ℕ ↦ ⌊(n : ℝ) * α⌋), m ≤ M)
    (A' : Set ℕ) (hA'_eq : A' = A \ {a ∈ A | f.eval (a : ℤ) ≤ M}) :
    Disjoint {m : ℤ | ∃ a : Fin k → ℕ, (∀ i, a i ∈ A') ∧ m = ∑ i, f.eval (a i : ℤ)}
      (Set.range fun n : ℕ ↦ ⌊(n : ℝ) * α⌋) := by
  rw [Set.disjoint_left]
  rintro m ⟨a, haA', rfl⟩ ⟨n, hn⟩
  have haA : ∀ i, a i ∈ A := fun i ↦ by
    rw [hA'_eq] at haA'
    exact (haA' i).1
  have hm_le : ∑ i, f.eval (a i : ℤ) ≤ M := hM _ ⟨⟨a, haA, rfl⟩, ⟨n, hn⟩⟩
  have hgt_M : M < f.eval (a ⟨0, by omega⟩ : ℤ) := by
    have hnot := (hA'_eq ▸ haA' ⟨0, by omega⟩).2
    simpa [Set.mem_ofPred_eq, haA ⟨0, by omega⟩] using hnot
  have hnonneg : ∀ i, 0 ≤ f.eval (a i : ℤ) := fun i ↦
    (eval_int_pos_of_pos hf_deg hf_nonneg (hA_pos (a i) (haA i))).le
  have hsingle : f.eval (a ⟨0, by omega⟩ : ℤ) ≤ ∑ i, f.eval (a i : ℤ) :=
    Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
  linarith

/-! ### Main theorem, `k = 2` special case, and `IsGreatest` density optimality -/

/-- Main theorem of Ding, Li, and Zhang (`arXiv:2509.25025`): for irrational `α > 1`, `k ≥ 2`,
nonconstant `f ∈ ℤ[X]` with nonnegative coefficients, and a set `A ⊆ ℕ_{>0}` with
`1 / k - 1 / (k * α) < Dynamics.upperNaturalDensity A` (which automatically forces `A` to be
infinite), the `k`-fold polynomial value set `{∑ i, f(aᵢ) | aᵢ ∈ A}` meets the Beatty sequence
`{⌊n * α⌋ | n ∈ ℕ}` in infinitely many integers. -/
theorem infinitely_many_poly_sum_eq_beatty
    {α : ℝ} (hα_gt : 1 < α) (hα_irr : Irrational α) {k : ℕ} (hk : 2 ≤ k)
    {f : Polynomial ℤ} (hf_deg : 1 ≤ f.natDegree) (hf_nonneg : ∀ i, 0 ≤ f.coeff i)
    {A : Set ℕ} (hA_pos : ∀ a ∈ A, 0 < a)
    (hA_dens : 1 / (k : ℝ) - 1 / ((k : ℝ) * α) < Dynamics.upperNaturalDensity A) :
    ({m : ℤ | ∃ a : Fin k → ℕ, (∀ i, a i ∈ A) ∧ m = ∑ i, f.eval (a i : ℤ)} ∩
      Set.range fun n : ℕ ↦ ⌊(n : ℝ) * α⌋).Infinite := by
  classical
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  by_contra hI_fin
  rw [Set.not_infinite] at hI_fin
  let M : ℤ := ∑ m ∈ hI_fin.toFinset, max m 0
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun m _ ↦ le_max_right m 0
  have hM_le : ∀ m ∈ {m : ℤ | ∃ a : Fin k → ℕ, (∀ i, a i ∈ A) ∧ m = ∑ i, f.eval (a i : ℤ)} ∩
      Set.range (fun n : ℕ ↦ ⌊(n : ℝ) * α⌋), m ≤ M := fun m hm ↦ by
    have hm_mem : m ∈ hI_fin.toFinset := hI_fin.mem_toFinset.mpr hm
    calc m ≤ max m 0 := le_max_left m 0
      _ ≤ M := Finset.single_le_sum (fun x _ ↦ le_max_right x 0) hm_mem
  let F : Set ℕ := {a ∈ A | f.eval (a : ℤ) ≤ M}
  have hF_sub : F ⊆ Set.Iic M.toNat := fun a ⟨haA, ha_le⟩ ↦ by
    have ha_self : (a : ℤ) ≤ f.eval (a : ℤ) :=
      eval_int_ge_self_of_pos hf_deg hf_nonneg (hA_pos a haA)
    have ha_M : (a : ℤ) ≤ (M.toNat : ℤ) := by
      rw [Int.toNat_of_nonneg hM_nonneg]
      exact ha_self.trans ha_le
    exact Int.ofNat_le.mp ha_M
  have hF_fin : F.Finite := (Set.finite_Iic M.toNat).subset hF_sub
  let A' : Set ℕ := A \ F
  have hA'_pos : ∀ a ∈ A', 0 < a := fun a ha ↦ hA_pos a ha.1
  have hA'_dens : Dynamics.upperNaturalDensity A' = Dynamics.upperNaturalDensity A :=
    Dynamics.upperNaturalDensity_diff_finite A hF_fin
  have hA'_disj : Disjoint
      {m : ℤ | ∃ a : Fin k → ℕ, (∀ i, a i ∈ A') ∧ m = ∑ i, f.eval (a i : ℤ)}
      (Set.range fun n : ℕ ↦ ⌊(n : ℝ) * α⌋) :=
    sum_poly_eval_avoid_beatty_of_gt hk hf_deg hf_nonneg hA_pos M hM_le A' rfl
  let 𝒜_α : Set UnitAddCircle :=
    (fun a : ℕ ↦ ((((f.eval (a : ℤ) : ℤ) : ℝ) / α : ℝ) : UnitAddCircle)) '' A'
  let K : Set UnitAddCircle := closure 𝒜_α
  let ℬ : Set UnitAddCircle := ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (1 - 1 / α) 1
  have hℬ_open : IsOpen ℬ := isOpen_coe_image_unitAddCircle isOpen_Ioo
  have h1α_lt : 1 / α < 1 := (div_lt_one hα_pos).mpr hα_gt
  have h1α_pos : 0 < 1 / α := by positivity
  have hℬ_sub : Set.Ioo (1 - 1 / α) 1 ⊆ Set.Ioo (0 : ℝ) 1 :=
    Set.Ioo_subset_Ioo_left (sub_pos.mpr h1α_lt).le
  have hℬ_vol : MeasureTheory.volume.real ℬ = 1 / α := by
    simp only [ℬ, MeasureTheory.Measure.real,
      volume_coe_image_eq_of_subset_Ioo_of_isOpen hℬ_sub isOpen_Ioo]
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
    ring
  have h𝒜_avoid : ∀ x : Fin k → UnitAddCircle, (∀ i, x i ∈ 𝒜_α) → ∑ i, x i ∉ ℬ := by
    intro x hx hsum_mem
    choose a haA' ha_eq using fun i ↦ hx i
    obtain ⟨b, hb, hb_eq⟩ := hsum_mem
    let S_sum : ℤ := ∑ i, f.eval (a i : ℤ)
    have hS_pos : 0 < S_sum := by
      have ha0 := (haA' ⟨0, by omega⟩).2
      have hgt0 : M < f.eval (a ⟨0, by omega⟩ : ℤ) := by
        simpa [F, Set.mem_ofPred_eq, (haA' ⟨0, by omega⟩).1] using ha0
      have hnonneg : ∀ i, 0 ≤ f.eval (a i : ℤ) := fun i ↦
        (eval_int_pos_of_pos hf_deg hf_nonneg (hA'_pos (a i) (haA' i))).le
      have hsingle : f.eval (a ⟨0, by omega⟩ : ℤ) ≤ S_sum :=
        Finset.single_le_sum (fun i _ ↦ hnonneg i) (Finset.mem_univ (⟨0, by omega⟩ : Fin k))
      linarith
    have hcoe_eq : (((S_sum : ℝ) / α : ℝ) : UnitAddCircle) = (b : UnitAddCircle) := by
      calc (((S_sum : ℝ) / α : ℝ) : UnitAddCircle)
          = (((∑ i, ((f.eval (a i : ℤ) : ℤ) : ℝ) / α : ℝ) : ℝ) : UnitAddCircle) := by
              simp [S_sum, Finset.sum_div]
        _ = ∑ i, ((((f.eval (a i : ℤ) : ℤ) : ℝ) / α : ℝ) : UnitAddCircle) :=
              map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
                (fun i ↦ ((f.eval (a i : ℤ) : ℤ) : ℝ) / α) Finset.univ
        _ = ∑ i, x i := by simp_rw [ha_eq]
        _ = (b : UnitAddCircle) := hb_eq.symm
    obtain ⟨m, hm⟩ := (coe_unitAddCircle_eq_iff ((S_sum : ℝ) / α) b).mp hcoe_eq
    have hlo : (m : ℝ) + 1 - 1 / α < (S_sum : ℝ) / α := by linarith [hb.1]
    have hhi : (S_sum : ℝ) / α < (m : ℝ) + 1 := by linarith [hb.2]
    have hmul_lo : ((m + 1 : ℤ) : ℝ) * α - 1 < (S_sum : ℝ) := by
      have := (mul_lt_mul_iff_right₀ hα_pos).mpr hlo
      have h1 : ((m : ℝ) + 1 - 1 / α) * α = ((m + 1 : ℤ) : ℝ) * α - 1 := by
        push_cast
        field_simp [hα_pos.ne']
      have h2 : (S_sum : ℝ) / α * α = (S_sum : ℝ) := div_mul_cancel₀ _ hα_pos.ne'
      linarith
    have hmul_hi : (S_sum : ℝ) < ((m + 1 : ℤ) : ℝ) * α := by
      have := (mul_lt_mul_iff_right₀ hα_pos).mpr hhi
      have h1 : ((m : ℝ) + 1) * α = ((m + 1 : ℤ) : ℝ) * α := by push_cast; rfl
      have h2 : (S_sum : ℝ) / α * α = (S_sum : ℝ) := div_mul_cancel₀ _ hα_pos.ne'
      linarith
    have hm1_pos : 0 < m + 1 := by
      have hprod_pos : (0 : ℝ) < ((m + 1 : ℤ) : ℝ) * α :=
        lt_trans (by exact_mod_cast hS_pos) hmul_hi
      have hm1_real : (0 : ℝ) < ((m + 1 : ℤ) : ℝ) :=
        pos_of_mul_pos_left hprod_pos hα_pos.le
      exact_mod_cast hm1_real
    let n : ℕ := (m + 1).toNat
    have hn_cast : (n : ℤ) = m + 1 := Int.toNat_of_nonneg hm1_pos.le
    have hfloor : ⌊(n : ℝ) * α⌋ = S_sum := by
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
      · have : (n : ℝ) = ((m + 1 : ℤ) : ℝ) := by exact_mod_cast hn_cast
        rw [this]
        exact hmul_hi.le
      · have : (n : ℝ) = ((m + 1 : ℤ) : ℝ) := by exact_mod_cast hn_cast
        rw [this]
        linarith
    exact Set.disjoint_left.mp hA'_disj ⟨a, haA', rfl⟩ ⟨n, hfloor⟩
  have hK_avoid : ∀ x : Fin k → UnitAddCircle, (∀ i, x i ∈ K) → ∑ i, x i ∉ ℬ := by
    let phi : (Fin k → UnitAddCircle) → UnitAddCircle := fun x ↦ ∑ i, x i
    have hphi_cont : Continuous phi := by
      dsimp only [phi]
      fun_prop
    have hclosed : IsClosed (phi ⁻¹' ℬᶜ) := hℬ_open.isClosed_compl.preimage hphi_cont
    have hsub : Set.pi Set.univ (fun _ : Fin k ↦ 𝒜_α) ⊆ phi ⁻¹' ℬᶜ := fun x hx ↦
      h𝒜_avoid x fun i ↦ hx i (Set.mem_univ i)
    have hcl_sub : closure (Set.pi Set.univ (fun _ : Fin k ↦ 𝒜_α)) ⊆ phi ⁻¹' ℬᶜ :=
      hclosed.closure_subset_iff.mpr hsub
    rw [closure_pi_set] at hcl_sub
    intro x hx
    exact hcl_sub fun i _ ↦ hx i
  have hK_vol_le :
      MeasureTheory.volume.real K ≤ 1 / (k : ℝ) - 1 / ((k : ℝ) * α) := by
    have htarget : (1 - 1 / α) / (k : ℝ) = 1 / (k : ℝ) - 1 / ((k : ℝ) * α) := by
      field_simp [hk_pos.ne', hα_pos.ne']
    rw [← htarget]
    by_contra! hgt
    obtain ⟨x, hxK, hxℬ⟩ := exists_fin_sum_mem_unitAddCircle_of_isOpen hk
      (sub_pos.mpr h1α_lt) (sub_lt_self 1 h1α_pos) hgt hℬ_open
      (by rw [hℬ_vol, sub_sub_cancel])
    exact hK_avoid x hxK hxℬ
  let target : ℝ := 1 / (k : ℝ) - 1 / ((k : ℝ) * α)
  let ε : ℝ := (Dynamics.upperNaturalDensity A' - target) / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε, target]
    linarith [hA_dens, hA'_dens]
  have hlt_vol : MeasureTheory.volume K < MeasureTheory.volume K + ENNReal.ofReal ε :=
    ENNReal.lt_add_right (MeasureTheory.measure_ne_top _ K) (ENNReal.ofReal_pos.mpr hε_pos).ne'
  obtain ⟨U, hKU, hUo, hU_lt⟩ := K.exists_isOpen_lt_of_lt _ hlt_vol
  have hU_real : MeasureTheory.volume.real U < target + ε := by
    have hfin : MeasureTheory.volume K + ENNReal.ofReal ε ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨MeasureTheory.measure_ne_top _ K, ENNReal.ofReal_ne_top⟩
    have htr := (ENNReal.toReal_lt_toReal (MeasureTheory.measure_ne_top _ U) hfin).mpr hU_lt
    rw [ENNReal.toReal_add (MeasureTheory.measure_ne_top _ K) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hε_pos.le] at htr
    change MeasureTheory.volume.real U < MeasureTheory.volume.real K + ε at htr
    linarith [hK_vol_le]
  have hKc : IsCompact K := isClosed_closure.isCompact
  obtain ⟨S, hS_rad, hS_sub, hK_sub⟩ := exists_finite_open_arc_cover_subset hKc hUo hKU
  let V : Set UnitAddCircle :=
    ⋃ cr ∈ S, ((↑) : ℝ → UnitAddCircle) '' Set.Ioo (cr.1 - cr.2) (cr.1 + cr.2)
  have hVo : IsOpen V :=
    isOpen_biUnion fun cr _ ↦ isOpen_coe_image_unitAddCircle isOpen_Ioo
  have hVU : V ⊆ U := Set.iUnion₂_subset hS_sub
  have hV_real_lt : MeasureTheory.volume.real V < target + ε :=
    (MeasureTheory.measureReal_mono hVU (MeasureTheory.measure_ne_top _ U)).trans_lt hU_real
  let J : Finset (Set ℝ) :=
    (S.image fun cr ↦
      Set.Ioo (cr.1 - cr.2 - ⌊cr.1 - cr.2⌋) (cr.1 + cr.2 - ⌊cr.1 - cr.2⌋) ∩ Set.Ioo 0 1) ∪
    (S.image fun cr ↦
      Set.Ioo (cr.1 - cr.2 - ⌊cr.1 - cr.2⌋ - 1) (cr.1 + cr.2 - ⌊cr.1 - cr.2⌋ - 1) ∩
        Set.Ioo 0 1)
  obtain ⟨hJ_ord, hJ_eq⟩ := pullback_finset_open_arcs_eq_biUnion hS_rad
  have hV_vol_eq : MeasureTheory.volume.real (⋃ I ∈ J, I) = MeasureTheory.volume.real V := by
    rw [← hJ_eq]
    have hproj := AddCircle.add_projection_respects_measure (1 : ℝ) 0 hVo.measurableSet
    rw [zero_add] at hproj
    have hae : MeasureTheory.volume ((((↑) : ℝ → UnitAddCircle) ⁻¹' V) ∩ Set.Ioo (0 : ℝ) 1) =
        MeasureTheory.volume (QuotientAddGroup.mk ⁻¹' V ∩ Set.Ioc (0 : ℝ) 1) :=
      MeasureTheory.measure_congr (Filter.EventuallyEqSet.inter .rfl MeasureTheory.Ioo_ae_eq_Ioc)
    rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def, hae, ← hproj]
  have hρ_irr : Irrational (1 / α) := by
    rw [one_div]
    exact hα_irr.inv
  let A_star : Set ℕ :=
    {n : ℕ | 0 < n ∧ Int.fract ((1 / α) * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ I ∈ J, I}
  have hA_star_dens := weyl_equidist_pos_interval_union hf_deg hρ_irr hJ_ord
  have hA'_sub_star : A' ⊆ A_star := by
    intro a haA'
    have ha_pos : 0 < a := hA'_pos a haA'
    refine ⟨ha_pos, ?_⟩
    rw [← hJ_eq]
    have hf_pos : 0 < f.eval (a : ℤ) := eval_int_pos_of_pos hf_deg hf_nonneg ha_pos
    have hirr_prod : Irrational ((1 / α) * (↑(f.eval (a : ℤ)) : ℝ)) :=
      hρ_irr.mul_intCast hf_pos.ne'
    have hfract_pos : 0 < Int.fract ((1 / α) * (↑(f.eval (a : ℤ)) : ℝ)) := by
      refine lt_of_le_of_ne (Int.fract_nonneg _) fun h0 ↦ ?_
      have hfloor_eq : (1 / α) * (↑(f.eval (a : ℤ)) : ℝ) =
          (⌊(1 / α) * (↑(f.eval (a : ℤ)) : ℝ)⌋ : ℝ) := by
        linarith [Int.floor_add_fract ((1 / α) * (↑(f.eval (a : ℤ)) : ℝ))]
      exact hirr_prod.ne_int _ hfloor_eq
    have hfract_Ioo : Int.fract ((1 / α) * (↑(f.eval (a : ℤ)) : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨hfract_pos, Int.fract_lt_one _⟩
    have hcoe_mem : ((Int.fract ((1 / α) * (↑(f.eval (a : ℤ)) : ℝ)) : ℝ) : UnitAddCircle) ∈ V := by
      rw [AddCircle.coe_fract, one_div, inv_mul_eq_div]
      exact hK_sub (subset_closure ⟨a, haA', rfl⟩)
    exact ⟨hcoe_mem, hfract_Ioo⟩
  have hA_star_upper : Dynamics.upperNaturalDensity A_star = MeasureTheory.volume.real V := by
    change Dynamics.upperNaturalDensity
        {n : ℕ | 0 < n ∧ Int.fract ((1 / α) * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ I ∈ J, I} =
      MeasureTheory.volume.real V
    rw [hA_star_dens.upperNaturalDensity_eq, hV_vol_eq]
  have hmono := Dynamics.upperNaturalDensity_mono hA'_sub_star
  rw [hA_star_upper] at hmono
  have hcontra : target + ε < Dynamics.upperNaturalDensity A' := by
    dsimp only [ε, target]
    linarith [hA_dens, hA'_dens]
  linarith

/-- Hegyvári's `k = 2` Beatty intersection theorem: for irrational `α > 1`, nonconstant
`f ∈ ℤ[X]` with nonnegative coefficients, and a set `A ⊆ ℕ_{>0}` with
`1 / 2 - 1 / (2 * α) < Dynamics.upperNaturalDensity A` (which forces `A` to be infinite), there
are infinitely many integers in `{f(a₁) + f(a₂) | a₁, a₂ ∈ A} ∩ {⌊n * α⌋ | n ∈ ℕ}`. -/
theorem hegyvari_k_two
    {α : ℝ} (hα_gt : 1 < α) (hα_irr : Irrational α)
    {f : Polynomial ℤ} (hf_deg : 1 ≤ f.natDegree) (hf_nonneg : ∀ i, 0 ≤ f.coeff i)
    {A : Set ℕ} (hA_pos : ∀ a ∈ A, 0 < a)
    (hA_dens : 1 / (2 : ℝ) - 1 / ((2 : ℝ) * α) < Dynamics.upperNaturalDensity A) :
    ({m : ℤ | ∃ a₁ ∈ A, ∃ a₂ ∈ A, m = f.eval (a₁ : ℤ) + f.eval (a₂ : ℤ)} ∩
      Set.range fun n : ℕ ↦ ⌊(n : ℝ) * α⌋).Infinite := by
  have hsum_eq :
      {m : ℤ | ∃ a : Fin 2 → ℕ, (∀ i, a i ∈ A) ∧ m = ∑ i, f.eval (a i : ℤ)} =
        {m : ℤ | ∃ a₁ ∈ A, ∃ a₂ ∈ A, m = f.eval (a₁ : ℤ) + f.eval (a₂ : ℤ)} := by
    ext m
    simp only [Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a 0, ha 0, a 1, ha 1, by simp [Fin.sum_univ_two]⟩
    · rintro ⟨a₁, ha₁, a₂, ha₂, rfl⟩
      refine ⟨![a₁, a₂], fun i ↦ by fin_cases i <;> assumption, ?_⟩
      simp [Fin.sum_univ_two]
  rw [← hsum_eq]
  exact infinitely_many_poly_sum_eq_beatty hα_gt hα_irr (le_refl 2) hf_deg hf_nonneg hA_pos hA_dens

/-- Optimality of Hegyvári's density threshold (asymptotic density form): for irrational `α > 1`,
`k ≥ 2`, and nonconstant `f ∈ ℤ[X]` with nonnegative coefficients, `1 / k - 1 / (k * α)` is the
greatest asymptotic natural density among infinite subsets `A ⊆ ℕ_{>0}` whose `k`-fold
polynomial value set avoids `{⌊n * α⌋ | n ∈ ℕ}`. -/
theorem isGreatest_density_avoiding_beatty
    {α : ℝ} (hα_gt : 1 < α) (hα_irr : Irrational α) {k : ℕ} (hk : 2 ≤ k)
    {f : Polynomial ℤ} (hf_deg : 1 ≤ f.natDegree) (hf_nonneg : ∀ i, 0 ≤ f.coeff i) :
    IsGreatest
      {d : ℝ | ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧
        ProbabilityTheory.HasAsymptoticDensity A d ∧
        Disjoint {m : ℤ | ∃ a : Fin k → ℕ, (∀ i, a i ∈ A) ∧ m = ∑ i, f.eval (a i : ℤ)}
          (Set.range fun n : ℕ ↦ ⌊(n : ℝ) * α⌋)}
      (1 / (k : ℝ) - 1 / ((k : ℝ) * α)) := by
  refine ⟨(hegyvari_exists_avoiding_beatty hα_gt hα_irr hk hf_deg hf_nonneg).2, ?_⟩
  rintro d ⟨A, _, hA_pos, hA_dens, hA_disj⟩
  by_contra! hd_gt
  have hA_upper : 1 / (k : ℝ) - 1 / ((k : ℝ) * α) < Dynamics.upperNaturalDensity A := by
    rwa [hA_dens.upperNaturalDensity_eq]
  have h_inf :=
    infinitely_many_poly_sum_eq_beatty hα_gt hα_irr hk hf_deg hf_nonneg hA_pos hA_upper
  exact Set.not_disjoint_iff_nonempty_inter.mpr h_inf.nonempty hA_disj

/-- Optimality of Hegyvári's density threshold (upper natural density form): for irrational `α > 1`,
`k ≥ 2`, and nonconstant `f ∈ ℤ[X]` with nonnegative coefficients, `1 / k - 1 / (k * α)` is the
greatest upper natural density among infinite subsets `A ⊆ ℕ_{>0}` whose `k`-fold polynomial value
set avoids `{⌊n * α⌋ | n ∈ ℕ}`. -/
theorem isGreatest_upperNaturalDensity_avoiding_beatty
    {α : ℝ} (hα_gt : 1 < α) (hα_irr : Irrational α) {k : ℕ} (hk : 2 ≤ k)
    {f : Polynomial ℤ} (hf_deg : 1 ≤ f.natDegree) (hf_nonneg : ∀ i, 0 ≤ f.coeff i) :
    IsGreatest
      {d : ℝ | ∃ A : Set ℕ, A.Infinite ∧ (∀ a ∈ A, 0 < a) ∧
        Dynamics.upperNaturalDensity A = d ∧
        Disjoint {m : ℤ | ∃ a : Fin k → ℕ, (∀ i, a i ∈ A) ∧ m = ∑ i, f.eval (a i : ℤ)}
          (Set.range fun n : ℕ ↦ ⌊(n : ℝ) * α⌋)}
      (1 / (k : ℝ) - 1 / ((k : ℝ) * α)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨_, A, hA_inf, hA_pos, hA_dens, hA_disj⟩ :=
      hegyvari_exists_avoiding_beatty hα_gt hα_irr hk hf_deg hf_nonneg
    exact ⟨A, hA_inf, hA_pos, hA_dens.upperNaturalDensity_eq, hA_disj⟩
  · rintro d ⟨A, _, hA_pos, rfl, hA_disj⟩
    by_contra! hd_gt
    have h_inf :=
      infinitely_many_poly_sum_eq_beatty hα_gt hα_irr hk hf_deg hf_nonneg hA_pos hd_gt
    exact Set.not_disjoint_iff_nonempty_inter.mpr h_inf.nonempty hA_disj

/-- Non-vacuity witness for `Papers.«arxiv-2509.25025».infinitely_many_poly_sum_eq_beatty` and
`Papers.«arxiv-2509.25025».hegyvari_k_two` at `α = √2`, `k = 2`, `f(X) = X^2`, and
`A = {n : ℕ | 0 < n}` (with `Dynamics.upperNaturalDensity A = 1 > 1 / 2 - 1 / (2 * √2)`). -/
theorem infinitely_many_poly_sum_eq_beatty_witness :
    ({m : ℤ | ∃ a₁ ∈ ({n : ℕ | 0 < n} : Set ℕ), ∃ a₂ ∈ ({n : ℕ | 0 < n} : Set ℕ),
        m = (Polynomial.X ^ 2 : Polynomial ℤ).eval (a₁ : ℤ) +
          (Polynomial.X ^ 2 : Polynomial ℤ).eval (a₂ : ℤ)} ∩
      Set.range fun n : ℕ ↦ ⌊(n : ℝ) * √2⌋).Infinite := by
  have hgt1 : (1 : ℝ) < √2 := by
    rw [Real.lt_sqrt zero_le_one]
    norm_num
  have hdeg : 1 ≤ (Polynomial.X ^ 2 : Polynomial ℤ).natDegree := by
    simp
  have hnonneg : ∀ i, 0 ≤ (Polynomial.X ^ 2 : Polynomial ℤ).coeff i := by
    intro i
    rw [Polynomial.coeff_X_pow]
    split_ifs <;> norm_num
  have heq : ({n : ℕ | 0 < n} : Set ℕ) = Set.univ \ {0} := by
    ext n
    simp [Nat.pos_iff_ne_zero]
  have hd : Dynamics.upperNaturalDensity {n : ℕ | 0 < n} = 1 := by
    rw [heq, Dynamics.upperNaturalDensity_diff_finite Set.univ (Set.finite_singleton 0),
      Dynamics.upperNaturalDensity_univ]
  have hdens : 1 / (2 : ℝ) - 1 / ((2 : ℝ) * √2) < Dynamics.upperNaturalDensity {n : ℕ | 0 < n} := by
    rw [hd]
    have hpos : (0 : ℝ) < 1 / ((2 : ℝ) * √2) := by positivity
    linarith
  exact hegyvari_k_two hgt1 irrational_sqrt_two hdeg hnonneg (fun _ ha ↦ ha) hdens

end Papers.arxiv_2509_25025
