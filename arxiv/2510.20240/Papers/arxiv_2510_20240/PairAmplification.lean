module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Álvarez, Antoni López-Martínez,
   "Li-Yorke chaos on fuzzy dynamical systems", arXiv:2510.20240 (v2),
   https://arxiv.org/abs/2510.20240v2, DOI: https://doi.org/10.1016/j.ins.2026.123527. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20240.ChaosHierarchy
public import Papers.arxiv_2510_20240.ZadehMetrics

import Mathlib.Analysis.Real.Cardinality

/-!
# Two-Step Fuzzy Estimates and Single-Pair Chaos Amplification

This module formalizes Lemma 3.2, Theorem 3.3,
and Remark 3.4(3) of *Li-Yorke chaos on fuzzy dynamical systems* by Illych Álvarez and Antoni
López-Martínez (`arXiv:2510.20240v2`):
1. **Two-step fuzzy estimates**: the uncountable family `twoStepFuzzySet K L` for $K \subsetneq L$,
   explicit level-set and Zadeh iterate identities, exact `distSup` formula, and exact
   `min (dist _ _) (α - β)` estimates for `distSkorokhod`, `distSendograph`, and `distEndograph`.
2. **Single-pair amplification**: reduction of single chaotic pairs `(x, y)` on `X` to nested
   compact pairs `(singletonCompact x, singletonCompact x ⊔ singletonCompact y)`, uncountable chaos
   on all four fuzzy hyperspaces from a single nested pair on `NonemptyCompacts X`, and
   unconditional `LY`/`DC2` amplification via `K ⊔ L`.

## Main declarations

- `twoStepFuzzy`, `twoStepFuzzySet`, `zadehMap_twoStepFuzzy`, `iterate_zadehMap_twoStepFuzzy`,
  `levelSet_twoStepFuzzy`, `not_countable_twoStepFuzzySet`, `distSup_iterate_twoStepFuzzy`,
  `distSkorokhod_iterate_twoStepFuzzy`, `distSendograph_iterate_twoStepFuzzy`,
  `distEndograph_iterate_twoStepFuzzy`
- `dist_iterate_hyperMap_singletonCompact_sup`, `pair_transfer_singletonCompact_sup`,
  `isUniformLiYorkeChaotic_zadehSup_of_pair`, `isUniformMeanLiYorkeChaotic_zadehSup_of_pair`,
  `isUniformDC1Chaotic_zadehSup_of_pair`, `isUniformDC1HalfChaotic_zadehSup_of_pair`,
  `isUniformDC2Chaotic_zadehSup_of_pair`, `isUniformDC2HalfChaotic_zadehSup_of_pair`,
  `isUniformDC3Chaotic_zadehSup_of_pair`, `isLiYorkeChaotic_zadeh_sko_send_endo_of_pair`,
  `isDC1Chaotic_zadeh_sko_send_endo_of_pair`, `isDC1HalfChaotic_zadeh_sko_send_endo_of_pair`,
  `isDC2Chaotic_zadeh_sko_send_endo_of_pair`, `isDC2HalfChaotic_zadeh_sko_send_endo_of_pair`,
  `isMeanLiYorkeChaotic_zadeh_sko_send_endo_of_pair`
- `dist_nonemptyCompacts_eq_max_sup`, `exists_subset_isLiYorkePair_of_isLiYorkePair`,
  `exists_subset_isDC2Pair_of_isDC2Pair`, `isLiYorkeChaotic_fuzzy_of_any_pair`,
  `isDC2Chaotic_fuzzy_of_any_pair`

## Source correspondence

Corresponds to `arXiv:2510.20240v2`
(`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`):
- Section 3.1, Lemma 3.2 (`\label{Lem:estimations}`, lines 548–661).
- Section 3.1, Theorem 3.3 (`\label{The:pairs}`, lines 665–698): parts (a)–(d).
- Section 3.1, Remark 3.4(3) (`\label{eq:d_H(K,L)=max{d_H(KUL,L),d_H(K,KUL)}}`, lines 707–761).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_20240

open Set Filter TopologicalSpace
open scoped Cardinal unitInterval

private lemma uncountable_image_of_inj {X Y : Type*} {ι : X → Y} {S : Set X}
    (hinj : Function.Injective ι) (hS : ¬ S.Countable) : ¬ (ι '' S).Countable :=
  fun himg ↦ hS ((himg.preimage hinj).mono (Set.subset_preimage_image ι S))

section Lemma32
variable {X : Type*} [MetricSpace X]

private lemma twoStep_last (α : unitInterval) :
    (![α, 1] : Fin 2 → unitInterval) (Fin.last 1) = 1 := rfl

/-- Two-step normal fuzzy set $u^\alpha = \max\{\chi_K, \alpha \chi_L\}$. -/
noncomputable def twoStepFuzzy (K L : NonemptyCompacts X) (α : unitInterval) :
    NormalFuzzySet X := stepFuzzy ![L, K] ![α, 1] rfl

private lemma twoStepFuzzy_def {K L : NonemptyCompacts X} {α : unitInterval} :
    twoStepFuzzy K L α = stepFuzzy ![L, K] ![α, 1] (twoStep_last α) := rfl

/-- Pointwise evaluation of `twoStepFuzzy K L α`. -/
@[simp, grind =] lemma twoStepFuzzy_apply (K L : NonemptyCompacts X) (α : unitInterval) (x : X) :
    twoStepFuzzy K L α x = max (charFuzzy K x) ((α : ℝ) * charFuzzy L x) := by
  rw [twoStepFuzzy_def, stepFuzzy_apply]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun l _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases l <;> [exact le_max_right _ _; simp]
  · exact (by simp : (charFuzzy K x : ℝ) = (![α, 1] 1 : ℝ) * charFuzzy (![L, K] 1) x) ▸
      Finset.le_sup' (fun l : Fin 2 ↦ (![α, 1] l : ℝ) * charFuzzy (![L, K] l) x) (Finset.mem_univ 1)
  · exact Finset.le_sup' (fun l : Fin 2 ↦ (![α, 1] l : ℝ) * charFuzzy (![L, K] l) x)
      (Finset.mem_univ 0)

/-- The two-step family $\widehat{S} = \{ u^\alpha \mid \alpha \in (0, 1) \}$ in
`NormalFuzzySet X`. -/
noncomputable def twoStepFuzzySet (K L : NonemptyCompacts X) : Set (NormalFuzzySet X) :=
  twoStepFuzzy K L '' Set.Ioo (0 : unitInterval) 1

lemma twoStepFuzzySet_def (K L : NonemptyCompacts X) :
    twoStepFuzzySet K L = twoStepFuzzy K L '' Set.Ioo (0 : unitInterval) 1 := rfl

@[simp, grind =] lemma mem_twoStepFuzzySet_iff {K L : NonemptyCompacts X} {u : NormalFuzzySet X} :
    u ∈ twoStepFuzzySet K L ↔ ∃ α : unitInterval, 0 < α ∧ α < 1 ∧ twoStepFuzzy K L α = u := by
  simp [twoStepFuzzySet, and_assoc]

/-- Action of `zadehMap f` on `twoStepFuzzy K L α`. -/
@[simp, grind =] theorem zadehMap_twoStepFuzzy {Y : Type*} [MetricSpace Y] (f : C(X, Y))
    (K L : NonemptyCompacts X) (α : unitInterval) :
    zadehMap f (twoStepFuzzy K L α) = twoStepFuzzy (hyperMap f K) (hyperMap f L) α := by
  rw [twoStepFuzzy_def, twoStepFuzzy_def, zadehMap_stepFuzzy]
  congr 1; funext l; fin_cases l <;> rfl

/-- Iterated action of `zadehMap f` on `twoStepFuzzy K L α`. -/
@[simp, grind =] theorem iterate_zadehMap_twoStepFuzzy (f : C(X, X)) (n : ℕ)
    (K L : NonemptyCompacts X) (α : unitInterval) :
    (zadehMap f)^[n] (twoStepFuzzy K L α) =
      twoStepFuzzy ((⇑(hyperMap f))^[n] K) ((⇑(hyperMap f))^[n] L) α := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, zadehMap_twoStepFuzzy,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-- Exact level-set formula for `twoStepFuzzy K L α` when `K ⊆ L` and `0 < α` (covering
`γ = 0`). -/
theorem levelSet_twoStepFuzzy {K L : NonemptyCompacts X} (hKL : (K : Set X) ⊆ L)
    {α : unitInterval} (hα : 0 < α) (γ : unitInterval) :
    (twoStepFuzzy K L α).levelSet γ = if γ ≤ α then L else K := by
  rw [twoStepFuzzy_def]; ext x
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := γ)) with hγ0 | hγpos
  · rw [← hγ0, ite_eq_left_iff.mpr fun h ↦ (h unitInterval.nonneg').elim]
    change x ∈ ((stepFuzzy ![L, K] ![α, 1] (twoStep_last α)).levelSet 0 : Set X) ↔ x ∈ L
    rw [coe_levelSet_stepFuzzy_zero]; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    exact ⟨fun ⟨l, _, hxl⟩ ↦ by fin_cases l <;> [exact hxl; exact hKL hxl], fun hx ↦ ⟨0, hα, hx⟩⟩
  · rw [coe_levelSet_stepFuzzy_of_pos _ _ _ hγpos]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]; split_ifs with hγα
    · exact ⟨fun ⟨l, _, hxl⟩ ↦ by fin_cases l <;> [exact hxl; exact hKL hxl], fun hx ↦ ⟨0, hγα, hx⟩⟩
    · exact ⟨fun ⟨l, hl, hxl⟩ ↦ by fin_cases l <;> [exact (hγα hl).elim; exact hxl],
        fun hx ↦ ⟨1, unitInterval.le_one', hx⟩⟩

/-- Injectivity of `α ↦ twoStepFuzzy K L α` whenever `K ⊆ L` and `K ≠ L`. -/
theorem twoStepFuzzy_injective {K L : NonemptyCompacts X} (hKL : (K : Set X) ⊆ L)
    (hne : K ≠ L) : Function.Injective (twoStepFuzzy K L) := by
  obtain ⟨x₀, hx₀L, hx₀K⟩ := Set.not_subset.mp
    (fun hLK ↦ hne (NonemptyCompacts.ext (Set.Subset.antisymm hKL hLK)))
  intro α β heq
  have hval := congrArg (fun u : NormalFuzzySet X ↦ u x₀) heq
  simp only [twoStepFuzzy_apply, charFuzzy_apply_of_notMem hx₀K, charFuzzy_apply_of_mem hx₀L,
    mul_one, max_eq_right α.2.1, max_eq_right β.2.1] at hval
  exact Subtype.ext hval

/-- Uncountability of `twoStepFuzzySet K L` whenever `K ⊆ L` and `K ≠ L`. -/
theorem not_countable_twoStepFuzzySet {K L : NonemptyCompacts X} (hKL : (K : Set X) ⊆ L)
    (hne : K ≠ L) : ¬ (twoStepFuzzySet K L).Countable := by
  intro hcnt
  have himg : (Subtype.val '' Set.Ioo (0 : unitInterval) 1).Countable :=
    ((hcnt.preimage (twoStepFuzzy_injective hKL hne)).mono
      (Set.subset_preimage_image (twoStepFuzzy K L) _)).image Subtype.val
  have heq : Subtype.val '' Set.Ioo (0 : unitInterval) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext x; exact ⟨fun ⟨_, ⟨h0, h1⟩, h⟩ ↦ h ▸ ⟨h0, h1⟩,
      fun ⟨h0, h1⟩ ↦ ⟨⟨x, h0.le, h1.le⟩, ⟨h0, h1⟩, rfl⟩⟩
  have hnot : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
    rw [← Cardinal.le_aleph0_iff_set_countable, Cardinal.mk_Ioo_real (by norm_num), not_le]
    exact Cardinal.aleph0_lt_continuum
  exact hnot (heq ▸ himg)

private lemma iterate_hyperMap_subset (f : C(X, X)) (j : ℕ) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) :
    (((⇑(hyperMap f))^[j] K : NonemptyCompacts X) : Set X) ⊆
      (((⇑(hyperMap f))^[j] L : NonemptyCompacts X) : Set X) := by
  rw [coe_iterate_hyperMap_apply, coe_iterate_hyperMap_apply]; exact Set.image_mono hKL

/-- Exact supremum distance between iterates of `twoStepFuzzy`. -/
theorem distSup_iterate_twoStepFuzzy (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) {α β : unitInterval} (hβ : 0 < β) (hβα : β < α) (j : ℕ) :
    distSup ((zadehMap f)^[j] (twoStepFuzzy K L β)) ((zadehMap f)^[j] (twoStepFuzzy K L α)) =
      dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L) := by
  have hKLj := iterate_hyperMap_subset f j hKL
  rw [iterate_zadehMap_twoStepFuzzy, iterate_zadehMap_twoStepFuzzy]
  refine le_antisymm (distSup_le_iff.mpr fun γ ↦ ?_) ?_
  · rw [levelSet_twoStepFuzzy hKLj hβ γ, levelSet_twoStepFuzzy hKLj (hβ.trans hβα) γ]
    split_ifs with h1 h2
    · simp
    · exact absurd (h1.trans_lt hβα) (not_lt.mpr (not_le.mp h2).le)
    · exact le_rfl
    · simp
  · have hle := dist_levelSet_le_distSup
      (twoStepFuzzy ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L) β)
      (twoStepFuzzy ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L) α) α
    rw [levelSet_twoStepFuzzy hKLj hβ α, levelSet_twoStepFuzzy hKLj (hβ.trans hβα) α] at hle
    simpa [hβα.not_ge] using hle

private noncomputable def plFun (a b x : ℝ) : ℝ :=
  if x ≤ a then (b / a) * x else ((1 - b) / (1 - a)) * (x - a) + b

private lemma continuous_plFun {a : ℝ} (ha0 : 0 < a) (b : ℝ) : Continuous (plFun a b) := by
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx ↦ ?_
  subst hx; rw [div_mul_cancel₀ _ ha0.ne', sub_self, mul_zero, zero_add]

private lemma strictMono_plFun {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) : StrictMono (plFun a b) := by
  intro x y hxy; have hm₁ := div_pos hb0 ha0
  have hm₂ := div_pos (sub_pos.mpr hb1) (sub_pos.mpr ha1)
  rw [plFun, plFun]; split_ifs with hx hy hy
  · exact mul_lt_mul_of_pos_left hxy hm₁
  · exact ((mul_le_mul_of_nonneg_left hx hm₁.le).trans_eq (div_mul_cancel₀ _ ha0.ne')).trans_lt
      (lt_add_of_pos_left b (mul_pos hm₂ (sub_pos.mpr (not_le.mp hy))))
  · exact absurd (hxy.le.trans hy) hx
  · linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hxy a) hm₂]

private lemma plFun_mem_unitInterval {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) {x : ℝ} (hx : x ∈ unitInterval) : plFun a b x ∈ unitInterval := by
  have hmono := (strictMono_plFun ha0 ha1 hb0 hb1).monotone
  have h0 : plFun a b 0 = 0 := by rw [plFun, ite_eq_left_iff.mpr fun h ↦ (h ha0.le).elim, mul_zero]
  have h1 : plFun a b 1 = 1 := by
    rw [plFun, ite_eq_right_iff.mpr fun h ↦ (ha1.not_ge h).elim]
    field_simp [(sub_pos.mpr ha1).ne']; ring
  exact ⟨h0 ▸ hmono hx.1, h1 ▸ hmono hx.2⟩

private lemma plFun_leftInverse {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (x : ℝ) : plFun b a (plFun a b x) = x := by
  by_cases hx : x ≤ a
  · have hpx : plFun a b x = (b / a) * x := by
      rw [plFun]; exact ite_eq_left_iff.mpr fun h ↦ (h hx).elim
    have hle : plFun a b x ≤ b := by
      rw [hpx]; exact (mul_le_mul_of_nonneg_left hx (div_nonneg hb0.le ha0.le)).trans_eq
        (div_mul_cancel₀ _ ha0.ne')
    rw [plFun, ite_eq_left_iff.mpr fun h ↦ (h hle).elim, hpx]; field_simp [ha0.ne', hb0.ne']
  · have hpx : plFun a b x = ((1 - b) / (1 - a)) * (x - a) + b := by
      rw [plFun]; exact ite_eq_right_iff.mpr fun h ↦ (hx h).elim
    have hgt : b < plFun a b x := by
      rw [hpx]; exact lt_add_of_pos_left b (mul_pos (div_pos (sub_pos.mpr hb1) (sub_pos.mpr ha1))
        (sub_pos.mpr (not_le.mp hx)))
    rw [plFun, ite_eq_right_iff.mpr fun h ↦ (hgt.not_ge h).elim, hpx]
    field_simp [(sub_pos.mpr ha1).ne', (sub_pos.mpr hb1).ne']; ring

private noncomputable def twoStepTimeChange {α β : unitInterval} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) : ProbabilityTheory.TimeChange01 where
  toFun γ := ⟨plFun α β γ, plFun_mem_unitInterval hα0 hα1 hβ0 hβ1 γ.2⟩
  invFun η := ⟨plFun β α η, plFun_mem_unitInterval hβ0 hβ1 hα0 hα1 η.2⟩
  left_inv γ := Subtype.ext (plFun_leftInverse hα0 hα1 hβ0 hβ1 γ)
  right_inv η := Subtype.ext (plFun_leftInverse hβ0 hβ1 hα0 hα1 η)
  continuous_toFun := ((continuous_plFun (unitInterval.coe_pos.mpr hα0) (β : ℝ)).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_plFun (unitInterval.coe_pos.mpr hβ0) (α : ℝ)).comp
    continuous_subtype_val).subtype_mk _
  strictMono' _ _ h := strictMono_plFun hα0 hα1 hβ0 hβ1 h

private lemma abs_sub_twoStepTimeChange_le {α β : unitInterval} (hβ0 : 0 < β) (hβα : β < α)
    (hα1 : α < 1) (γ : unitInterval) :
    |(twoStepTimeChange (hβ0.trans hβα) hα1 hβ0 (hβα.trans hα1) γ : ℝ) - (γ : ℝ)| ≤
      (α : ℝ) - (β : ℝ) := by
  have hα0 : (0 : ℝ) < α := hβ0.trans hβα
  have hab : (0 : ℝ) ≤ (α : ℝ) - (β : ℝ) := sub_nonneg.mpr hβα.le
  change |plFun α β γ - (γ : ℝ)| ≤ (α : ℝ) - (β : ℝ); rw [plFun]; split_ifs with hγα
  · have hid : (β : ℝ) / (α : ℝ) * (γ : ℝ) - (γ : ℝ) =
        -(((α : ℝ) - (β : ℝ)) / (α : ℝ) * (γ : ℝ)) := by field_simp [hα0.ne']; ring
    rw [hid, abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg hab hα0.le) γ.2.1)]
    exact (mul_le_mul_of_nonneg_left hγα
      (div_nonneg hab hα0.le)).trans_eq (div_mul_cancel₀ _ hα0.ne')
  · have h1α : (0 : ℝ) < 1 - (α : ℝ) := sub_pos.mpr hα1
    have hid : (1 - (β : ℝ)) / (1 - (α : ℝ)) * ((γ : ℝ) - (α : ℝ)) + (β : ℝ) - (γ : ℝ) =
        -(((α : ℝ) - (β : ℝ)) / (1 - (α : ℝ)) * (1 - (γ : ℝ))) := by field_simp [h1α.ne']; ring
    rw [hid, abs_neg, abs_of_nonneg (mul_nonneg (div_nonneg hab h1α.le) (sub_nonneg.mpr γ.2.2))]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (not_le.mp hγα).le 1)
      (div_nonneg hab h1α.le)).trans_eq (div_mul_cancel₀ _ h1α.ne')

private lemma distSkorokhod_iterate_twoStepFuzzy_le (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) {α β : unitInterval} (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (j : ℕ) :
    distSkorokhod ((zadehMap f)^[j] (twoStepFuzzy K L β))
        ((zadehMap f)^[j] (twoStepFuzzy K L α)) ≤
      min (dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L)) ((α : ℝ) - (β : ℝ)) := by
  refine le_min ((distSkorokhod_le_distSup _ _).trans_eq
    (distSup_iterate_twoStepFuzzy f hKL hβ hβα j)) ?_
  have hKLj := iterate_hyperMap_subset f j hKL; have hα0 : 0 < α := hβ.trans hβα
  let ξ := twoStepTimeChange hα0 hα hβ (hβα.trans hα)
  have hξα : ξ α = β := Subtype.ext (by
    change plFun α β α = β
    rw [plFun, ite_eq_left_iff.mpr fun h ↦ (h le_rfl).elim,
      div_mul_cancel₀ _ (unitInterval.coe_pos.mpr hα0).ne'])
  have hdist_ξ : sSup (Set.range fun γ : unitInterval ↦ |(ξ γ : ℝ) - (γ : ℝ)|) ≤
      (α : ℝ) - (β : ℝ) := csSup_le (Set.range_nonempty _)
    (by rintro _ ⟨γ, rfl⟩; exact abs_sub_twoStepTimeChange_le hβ hβα hα γ)
  have heq : (zadehMap f)^[j] (twoStepFuzzy K L β) =
      ((zadehMap f)^[j] (twoStepFuzzy K L α)).compTimeChange ξ := by
    rw [NormalFuzzySet.ext_levelSet_iff, iterate_zadehMap_twoStepFuzzy,
      iterate_zadehMap_twoStepFuzzy]
    intro γ; rw [levelSet_compTimeChange, levelSet_twoStepFuzzy hKLj hβ γ,
      levelSet_twoStepFuzzy hKLj hα0 (ξ⁻¹ γ)]
    have hiff : ξ⁻¹ γ ≤ α ↔ γ ≤ β :=
      ⟨fun h ↦ hξα ▸ (ξ.apply_inv_apply γ).symm.trans_le (ξ.monotone h),
        fun h ↦ (ξ⁻¹.monotone (hξα ▸ h)).trans_eq (ξ.inv_apply_apply α)⟩
    by_cases hγ : γ ≤ β <;> simp [hγ, hiff.mpr, mt hiff.mp]
  refine distSkorokhod_le_of_witness ξ hdist_ξ ?_
  rw [← heq, distSup_self]; linarith [show (β : ℝ) < α from hβα]

private lemma le_distEndograph_iterate_twoStepFuzzy (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) {α β : unitInterval} (hβ : 0 < β) (j : ℕ) :
    min (dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L)) ((α : ℝ) - (β : ℝ)) ≤
      distEndograph ((zadehMap f)^[j] (twoStepFuzzy K L β))
        ((zadehMap f)^[j] (twoStepFuzzy K L α)) := by
  let Kj := (⇑(hyperMap f))^[j] K; let Lj := (⇑(hyperMap f))^[j] L
  have hKLj : (Kj : Set X) ⊆ Lj := iterate_hyperMap_subset f j hKL
  by_contra! hlt
  obtain ⟨x, hxL, hxnot⟩ := Set.not_subset.mp fun hsub ↦ (lt_min_iff.mp hlt).1.not_ge
    ((dist_nonemptyCompacts_le_iff Kj Lj (distEndograph_nonneg _ _)).mpr
      ⟨hKLj.trans (self_subset_closedThickening (Lj : Set X) (distEndograph_nonneg _ _)), hsub⟩)
  have hx_mem : (x, α) ∈ ((zadehMap f)^[j] (twoStepFuzzy K L α)).endograph.1 := by
    rw [iterate_zadehMap_twoStepFuzzy, mem_endograph_iff, twoStepFuzzy_apply,
      charFuzzy_apply_of_mem hxL, mul_one]; exact le_max_right _ _
  obtain ⟨⟨y, γ⟩, hyγ, hdist⟩ := ((distEndograph_le_iff (distEndograph_nonneg _ _)).mp le_rfl).2
    hx_mem
  rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq] at hdist
  rcases le_or_gt γ β with hγβ | hβγ
  · have hle : (α : ℝ) - (β : ℝ) ≤ |(α : ℝ) - (γ : ℝ)| :=
      (sub_le_sub_left (show (γ : ℝ) ≤ β from hγβ) _).trans (le_abs_self _)
    linarith [(le_max_right _ _).trans hdist, (lt_min_iff.mp hlt).2]
  · have hyK : y ∈ Kj := by
      have hyl : y ∈ ((zadehMap f)^[j] (twoStepFuzzy K L β)).levelSet γ :=
        (((zadehMap f)^[j] (twoStepFuzzy K L β)).mem_levelSet_iff_of_pos (hβ.trans hβγ)).mpr
          (mem_endograph_iff.mp hyγ)
      rw [iterate_zadehMap_twoStepFuzzy, levelSet_twoStepFuzzy hKLj hβ γ] at hyl
      simpa [hβγ.not_ge] using hyl
    exact hxnot ⟨y, hyK, (le_max_left _ _).trans hdist⟩

/-- Exact two-step iterate distance formula for `distSkorokhod`. -/
theorem distSkorokhod_iterate_twoStepFuzzy (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) {α β : unitInterval} (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (j : ℕ) :
    distSkorokhod ((zadehMap f)^[j] (twoStepFuzzy K L β))
        ((zadehMap f)^[j] (twoStepFuzzy K L α)) =
      min (dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L)) ((α : ℝ) - (β : ℝ)) :=
  le_antisymm (distSkorokhod_iterate_twoStepFuzzy_le f hKL hβ hβα hα j)
    ((le_distEndograph_iterate_twoStepFuzzy f hKL hβ j).trans
      ((distEndograph_le_distSendograph _ _).trans (distSendograph_le_distSkorokhod _ _)))

/-- Exact two-step iterate distance formula for `distSendograph`. -/
theorem distSendograph_iterate_twoStepFuzzy (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) {α β : unitInterval} (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (j : ℕ) :
    distSendograph ((zadehMap f)^[j] (twoStepFuzzy K L β))
        ((zadehMap f)^[j] (twoStepFuzzy K L α)) =
      min (dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L)) ((α : ℝ) - (β : ℝ)) :=
  le_antisymm ((distSendograph_le_distSkorokhod _ _).trans
      (distSkorokhod_iterate_twoStepFuzzy_le f hKL hβ hβα hα j))
    ((le_distEndograph_iterate_twoStepFuzzy f hKL hβ j).trans (distEndograph_le_distSendograph _ _))

/-- Exact two-step iterate distance formula for `distEndograph`. -/
theorem distEndograph_iterate_twoStepFuzzy (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) {α β : unitInterval} (hβ : 0 < β) (hβα : β < α) (hα : α < 1)
    (j : ℕ) :
    distEndograph ((zadehMap f)^[j] (twoStepFuzzy K L β))
        ((zadehMap f)^[j] (twoStepFuzzy K L α)) =
      min (dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L)) ((α : ℝ) - (β : ℝ)) :=
  le_antisymm ((distEndograph_le_distSendograph _ _).trans
      ((distSendograph_le_distSkorokhod _ _).trans
        (distSkorokhod_iterate_twoStepFuzzy_le f hKL hβ hβα hα j)))
    (le_distEndograph_iterate_twoStepFuzzy f hKL hβ j)

end Lemma32

section Theorem33AndRemark34
variable {X : Type*} [MetricSpace X]

private lemma iterate_hyperMap_sup (f : C(X, X)) (j : ℕ) (K L : NonemptyCompacts X) :
    (⇑(hyperMap f))^[j] (K ⊔ L) = (⇑(hyperMap f))^[j] K ⊔ (⇑(hyperMap f))^[j] L := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, hyperMap_sup,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

/-! ### Theorem 3.3(a): Reduction from `(x, y)` to `({x}, {x, y})` -/

/-- Exact iterate-distance preservation between `(x, y)` and
`(singletonCompact x, singletonCompact x ⊔ singletonCompact y)`. -/
theorem dist_iterate_hyperMap_singletonCompact_sup (f : C(X, X)) (x y : X) (j : ℕ) :
    dist ((⇑(hyperMap f))^[j] (singletonCompact x))
        ((⇑(hyperMap f))^[j] (singletonCompact x ⊔ singletonCompact y)) =
      dist ((⇑f)^[j] x) ((⇑f)^[j] y) := by
  rw [iterate_hyperMap_sup, iterate_hyperMap_singletonCompact, iterate_hyperMap_singletonCompact,
    dist_singletonCompact_eq_sSup, NonemptyCompacts.coe_sup, coe_singletonCompact,
    coe_singletonCompact, Set.image_union, Set.image_singleton, Set.image_singleton]
  have hset : ({dist ((⇑f)^[j] x) ((⇑f)^[j] x)} : Set ℝ) ∪ {dist ((⇑f)^[j] x) ((⇑f)^[j] y)} =
      {0, dist ((⇑f)^[j] x) ((⇑f)^[j] y)} := by ext z; simp [dist_self, or_comm]
  rw [hset]
  have hbdd : BddAbove ({0, dist ((⇑f)^[j] x) ((⇑f)^[j] y)} : Set ℝ) :=
    ⟨dist ((⇑f)^[j] x) ((⇑f)^[j] y), by rintro z (rfl | rfl) <;> [exact dist_nonneg; exact le_rfl]⟩
  refine le_antisymm (csSup_le (Set.insert_nonempty _ _) ?_)
    (le_csSup ⟨dist ((⇑f)^[j] x) ((⇑f)^[j] y), by rintro z (rfl | rfl) <;> [exact dist_nonneg;
      exact le_rfl]⟩ (Set.mem_insert_of_mem _ rfl))
  rintro z (rfl | rfl) <;> [exact dist_nonneg; exact le_rfl]

/-- Nested pair reductions `(x, y) ↦ (singletonCompact x, singletonCompact x ⊔ singletonCompact y)`
for all 7 pair notions. -/
theorem pair_transfer_singletonCompact_sup (f : C(X, X)) (x y : X) :
    ((singletonCompact x : Set X) ⊆ ↑(singletonCompact x ⊔ singletonCompact y)) ∧
    (IsLiYorkePair f x y →
      IsLiYorkePair (hyperMap f) (singletonCompact x) (singletonCompact x ⊔ singletonCompact y)) ∧
    (IsMeanLiYorkePair f x y → IsMeanLiYorkePair (hyperMap f) (singletonCompact x)
      (singletonCompact x ⊔ singletonCompact y)) ∧
    (IsDC1Pair f x y →
      IsDC1Pair (hyperMap f) (singletonCompact x) (singletonCompact x ⊔ singletonCompact y)) ∧
    (IsDC1HalfPair f x y →
      IsDC1HalfPair (hyperMap f) (singletonCompact x) (singletonCompact x ⊔ singletonCompact y)) ∧
    (IsDC2Pair f x y →
      IsDC2Pair (hyperMap f) (singletonCompact x) (singletonCompact x ⊔ singletonCompact y)) ∧
    (IsDC2HalfPair f x y →
      IsDC2HalfPair (hyperMap f) (singletonCompact x) (singletonCompact x ⊔ singletonCompact y)) ∧
    (IsDC3Pair f x y →
      IsDC3Pair (hyperMap f) (singletonCompact x) (singletonCompact x ⊔ singletonCompact y)) :=
  have hiff := isPair_iff_of_dist_eq (dist_iterate_hyperMap_singletonCompact_sup f x y)
  ⟨Set.subset_union_left, hiff.2.1.mpr, hiff.2.2.2.1.mpr, hiff.2.2.2.2.2.1.mpr,
    hiff.2.2.2.2.2.2.1.mpr, hiff.2.2.2.2.2.2.2.2.1.mpr, hiff.2.2.2.2.2.2.2.2.2.2.1.mpr,
    hiff.2.2.2.2.2.2.2.2.2.2.2.2.mpr⟩

/-! ### Theorem 3.3(b): Single nested pair to uniform chaos on `FuzzySup X` -/

private lemma sup_twoStep_dist_eq (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) {u v : FuzzySup X}
    (hu : u ∈ FuzzySup.ofFuzzy '' twoStepFuzzySet K L)
    (hv : v ∈ FuzzySup.ofFuzzy '' twoStepFuzzySet K L) (hne : u ≠ v) (j : ℕ) :
    dist ((⇑(zadehSup f))^[j] u) ((⇑(zadehSup f))^[j] v) =
      dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L) := by
  rcases hu with ⟨_, ⟨α, ⟨hα0, _⟩, rfl⟩, rfl⟩; rcases hv with ⟨_, ⟨β, ⟨hβ0, _⟩, rfl⟩, rfl⟩
  rcases lt_or_gt_of_ne (fun h : α = β ↦ hne (by subst h; rfl)) with hαβ | hβα
  · simp only [iterate_zadehSup_ofFuzzy, FuzzySup.dist_ofFuzzy]
    exact distSup_iterate_twoStepFuzzy f hKL hα0 hαβ j
  · rw [dist_comm]; simp only [iterate_zadehSup_ofFuzzy, FuzzySup.dist_ofFuzzy]
    exact distSup_iterate_twoStepFuzzy f hKL hβ0 hβα j

private lemma sup_twoStep_uncountable {K L : NonemptyCompacts X} (hKL : (K : Set X) ⊆ L)
    (hne : K ≠ L) : ¬ (FuzzySup.ofFuzzy '' twoStepFuzzySet K L).Countable :=
  uncountable_image_of_inj FuzzySup.ofFuzzy_injective (not_countable_twoStepFuzzySet hKL hne)

/-- Single nested Li-Yorke pair for `hyperMap f` implies `zadehSup f` is `U-LYC`. -/
theorem isUniformLiYorkeChaotic_zadehSup_of_pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) (h : IsLiYorkePair (hyperMap f) K L) :
    IsUniformLiYorkeChaotic (zadehSup f) :=
  let ⟨ε, hmod⟩ := isLiYorkePair_iff_exists_modulus.mp h
  ⟨ε, FuzzySup.ofFuzzy '' twoStepFuzzySet K L, sup_twoStep_uncountable hKL h.ne, hmod.1,
    fun _ hu _ hv hne ↦ ((isPair_iff_of_dist_eq (sup_twoStep_dist_eq f hKL hu hv hne)).1 ε).mpr
      hmod⟩
/-- Single nested mean Li-Yorke pair for `hyperMap f` implies `zadehSup f` is `U-MLYC`. -/
theorem isUniformMeanLiYorkeChaotic_zadehSup_of_pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) (h : IsMeanLiYorkePair (hyperMap f) K L) :
    IsUniformMeanLiYorkeChaotic (zadehSup f) :=
  let ⟨ε, hmod⟩ := isMeanLiYorkePair_iff_exists_modulus.mp h
  ⟨ε, FuzzySup.ofFuzzy '' twoStepFuzzySet K L, sup_twoStep_uncountable hKL h.ne, hmod.1,
    fun _ hu _ hv hne ↦ ((isPair_iff_of_dist_eq (sup_twoStep_dist_eq f hKL hu hv hne)).2.2.1
      ε).mpr hmod⟩
/-- Single nested DC1 pair for `hyperMap f` implies `zadehSup f` is `U-DC1`. -/
theorem isUniformDC1Chaotic_zadehSup_of_pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) (h : IsDC1Pair (hyperMap f) K L) :
    IsUniformDC1Chaotic (zadehSup f) :=
  let ⟨ε, hmod⟩ := h
  ⟨ε, FuzzySup.ofFuzzy '' twoStepFuzzySet K L, sup_twoStep_uncountable hKL h.ne, hmod.1,
    fun _ hu _ hv hne' ↦ ((isPair_iff_of_dist_eq (sup_twoStep_dist_eq f hKL hu hv hne')).2.2.2.2.1
      ε).mpr hmod⟩
/-- Single nested DC1½ pair for `hyperMap f` implies `zadehSup f` is `U-DC1½`. -/
theorem isUniformDC1HalfChaotic_zadehSup_of_pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) (h : IsDC1HalfPair (hyperMap f) K L) :
    IsUniformDC1HalfChaotic (zadehSup f) := by
  refine ⟨FuzzySup.ofFuzzy '' twoStepFuzzySet K L, sup_twoStep_uncountable hKL h.ne,
    ⟨fun _ hu _ hv hne ↦ (isPair_iff_of_dist_eq
      (sup_twoStep_dist_eq f hKL hu hv hne)).2.2.2.2.2.2.1.mpr h, fun η hη ↦ ?_⟩⟩
  obtain ⟨δ₀, hδ₀, hlt⟩ := Metric.tendsto_nhdsWithin_nhds.mp h.1 η hη
  refine ⟨δ₀, hδ₀, fun δ hδ0 hδlt u hu v hv hne ↦ ?_⟩
  rw [(functionals_congr_of_dist_eq (sup_twoStep_dist_eq f hKL hu hv hne)).2.2.2.2.1 δ]
  have hd := hlt hδ0 (by rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hδlt)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (lowerDistFun_nonneg _ _ _ _)] at hd
/-- Single nested DC2 pair for `hyperMap f` implies `zadehSup f` is `U-DC2`. -/
theorem isUniformDC2Chaotic_zadehSup_of_pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) (h : IsDC2Pair (hyperMap f) K L) :
    IsUniformDC2Chaotic (zadehSup f) :=
  let ⟨ε, hmod⟩ := h
  ⟨ε, FuzzySup.ofFuzzy '' twoStepFuzzySet K L, sup_twoStep_uncountable hKL h.ne, hmod.1,
    hmod.2.1, fun _ hu _ hv hne' ↦ ((isPair_iff_of_dist_eq
      (sup_twoStep_dist_eq f hKL hu hv hne')).2.2.2.2.2.2.2.1 ε).mpr hmod⟩
/-- Single nested DC2½ pair for `hyperMap f` implies `zadehSup f` is `U-DC2½`. -/
theorem isUniformDC2HalfChaotic_zadehSup_of_pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) (h : IsDC2HalfPair (hyperMap f) K L) :
    IsUniformDC2HalfChaotic (zadehSup f) :=
  let ⟨ε, c, hmod⟩ := h
  ⟨ε, c, FuzzySup.ofFuzzy '' twoStepFuzzySet K L, sup_twoStep_uncountable hKL h.ne, hmod.1,
    hmod.2.1, fun _ hu _ hv hne' ↦ ((isPair_iff_of_dist_eq
      (sup_twoStep_dist_eq f hKL hu hv hne')).2.2.2.2.2.2.2.2.2.1 ε c).mpr hmod⟩
/-- Single nested DC3 pair for `hyperMap f` implies `zadehSup f` is `U-DC3`. -/
theorem isUniformDC3Chaotic_zadehSup_of_pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) (h : IsDC3Pair (hyperMap f) K L) :
    IsUniformDC3Chaotic (zadehSup f) :=
  let ⟨a, b, hmod⟩ := h
  ⟨a, b, FuzzySup.ofFuzzy '' twoStepFuzzySet K L, sup_twoStep_uncountable hKL h.ne, hmod.1,
    hmod.2.1, fun _ hu _ hv hne' ↦ ((isPair_iff_of_dist_eq
      (sup_twoStep_dist_eq f hKL hu hv hne')).2.2.2.2.2.2.2.2.2.2.2.1 a b).mpr hmod⟩

/-! ### Theorem 3.3(c) & (d): Single nested pair to chaos on `FuzzySkorokhod`,
`FuzzySendograph`, and `FuzzyEndograph` -/

private def PairToChaos (f : C(X, X)) {Y : Type*} [MetricSpace Y] (g : C(Y, Y))
    (K L : NonemptyCompacts X) : Prop :=
  (IsLiYorkePair (hyperMap f) K L → IsLiYorkeChaotic g) ∧
  (IsDC1Pair (hyperMap f) K L → IsDC1Chaotic g) ∧
  (IsDC1HalfPair (hyperMap f) K L → IsDC1HalfChaotic g) ∧
  (IsDC2Pair (hyperMap f) K L → IsDC2Chaotic g) ∧
  (IsDC2HalfPair (hyperMap f) K L → IsDC2HalfChaotic g) ∧
  (IsMeanLiYorkePair (hyperMap f) K L →
    (∃ r > 0, ∀ j ≥ 1, dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L) ≤ r) →
    IsMeanLiYorkeChaotic g)

private lemma twoStep_min_transfer {Y : Type*} [MetricSpace Y] (f : C(X, X)) (g : C(Y, Y))
    (ι : NormalFuzzySet X → Y) (hinj : Function.Injective ι)
    (ρ : NormalFuzzySet X → NormalFuzzySet X → ℝ) (hρ_eq : ∀ u v, dist (ι u) (ι v) = ρ u v)
    (hiter : ∀ j u, (⇑g)^[j] (ι u) = ι ((zadehMap f)^[j] u))
    {K L : NonemptyCompacts X} (hKL : (K : Set X) ⊆ L) (hne : K ≠ L)
    (hρ_est : ∀ ⦃α β : unitInterval⦄, 0 < α → α < β → β < 1 → ∀ j : ℕ,
      ρ ((zadehMap f)^[j] (twoStepFuzzy K L α)) ((zadehMap f)^[j] (twoStepFuzzy K L β)) =
        min (dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L)) ((β : ℝ) - (α : ℝ))) :
    PairToChaos f g K L := by
  let S := ι '' twoStepFuzzySet K L
  have hcnt : ¬ S.Countable := uncountable_image_of_inj hinj (not_countable_twoStepFuzzySet hKL hne)
  have hmin : ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → u ≠ v → ∃ c > 0, ∀ j : ℕ,
      dist ((⇑g)^[j] u) ((⇑g)^[j] v) =
        min (dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L)) c := by
    rintro _ ⟨_, ⟨α, ⟨hα0, hα1⟩, rfl⟩, rfl⟩ _ ⟨_, ⟨β, ⟨hβ0, hβ1⟩, rfl⟩, rfl⟩ huv
    rcases lt_or_gt_of_ne (fun h : α = β ↦ huv (by subst h; rfl)) with hαβ | hβα
    · exact ⟨(β : ℝ) - (α : ℝ), sub_pos.mpr hαβ, fun j ↦ by
        rw [hiter, hiter, hρ_eq]; exact hρ_est hα0 hαβ hβ1 j⟩
    · exact ⟨(α : ℝ) - (β : ℝ), sub_pos.mpr hβα, fun j ↦ by
        rw [dist_comm, hiter, hiter, hρ_eq]; exact hρ_est hβ0 hβα hα1 j⟩
  refine ⟨fun h ↦ let ⟨ε, hm⟩ := isLiYorkePair_iff_exists_modulus.mp h; ⟨S, hcnt,
      fun u hu v hv huv ↦ let ⟨c, hc, hd⟩ := hmin hu hv huv
      isLiYorkePair_iff_exists_modulus.mpr ⟨min ε c, isLiYorkeModulusPair_of_dist_eq_min hc hd hm⟩⟩,
    fun ⟨ε, h⟩ ↦ ⟨S, hcnt, fun u hu v hv huv ↦ let ⟨c, hc, hd⟩ := hmin hu hv huv
      ⟨min ε c, isDC1ModulusPair_of_dist_eq_min hc hd h⟩⟩,
    fun h ↦ ⟨S, hcnt, fun u hu v hv huv ↦ let ⟨c, hc, hd⟩ := hmin hu hv huv
      isDC1HalfPair_of_dist_eq_min hc hd h⟩,
    fun ⟨ε, h⟩ ↦ ⟨S, hcnt, fun u hu v hv huv ↦ let ⟨c, hc, hd⟩ := hmin hu hv huv
      ⟨min ε c, isDC2ModulusPair_of_dist_eq_min hc hd h⟩⟩,
    fun ⟨ε, m, h⟩ ↦ ⟨S, hcnt, fun u hu v hv huv ↦ let ⟨c, hc, hd⟩ := hmin hu hv huv
      ⟨min ε c, m, isDC2HalfModulusPair_of_dist_eq_min hc hd h⟩⟩,
    fun h ⟨r, hr_pos, hr⟩ ↦ by
      obtain ⟨ε, hm⟩ := (isMeanLiYorkePair_iff_isDC2Pair (hyperMap f) hr_pos hr).mp h
      exact ⟨S, hcnt, fun u hu v hv huv ↦ let ⟨c, hc, hd⟩ := hmin hu hv huv
        (isMeanLiYorkePair_iff_isDC2Pair g hr_pos fun j hj ↦ hd j ▸ (min_le_left _ _).trans
          (hr j hj)).mpr ⟨min ε c, isDC2ModulusPair_of_dist_eq_min hc hd hm⟩⟩⟩

private lemma sko_send_endo_of_pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) (hne : K ≠ L) : PairToChaos f (zadehSkorokhod f) K L ∧
      PairToChaos f (zadehSendograph f) K L ∧ PairToChaos f (zadehEndograph f) K L :=
  ⟨twoStep_min_transfer f (zadehSkorokhod f) FuzzySkorokhod.ofFuzzy FuzzySkorokhod.ofFuzzy_injective
      distSkorokhod FuzzySkorokhod.dist_ofFuzzy (iterate_zadehSkorokhod_ofFuzzy f) hKL hne
      fun _ _ h0 h1 h2 j ↦ distSkorokhod_iterate_twoStepFuzzy f hKL h0 h1 h2 j,
   twoStep_min_transfer f (zadehSendograph f) FuzzySendograph.ofFuzzy
      FuzzySendograph.ofFuzzy_injective distSendograph FuzzySendograph.dist_ofFuzzy
      (iterate_zadehSendograph_ofFuzzy f) hKL hne
      fun _ _ h0 h1 h2 j ↦ distSendograph_iterate_twoStepFuzzy f hKL h0 h1 h2 j,
   twoStep_min_transfer f (zadehEndograph f) FuzzyEndograph.ofFuzzy FuzzyEndograph.ofFuzzy_injective
      distEndograph FuzzyEndograph.dist_ofFuzzy (iterate_zadehEndograph_ofFuzzy f) hKL hne
      fun _ _ h0 h1 h2 j ↦ distEndograph_iterate_twoStepFuzzy f hKL h0 h1 h2 j⟩

/-- Single nested Li-Yorke pair implies `zadehSkorokhod`, `zadehSendograph`, `zadehEndograph`
are `IsLiYorkeChaotic`. -/
theorem isLiYorkeChaotic_zadeh_sko_send_endo_of_pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) (h : IsLiYorkePair (hyperMap f) K L) :
    IsLiYorkeChaotic (zadehSkorokhod f) ∧ IsLiYorkeChaotic (zadehSendograph f) ∧
      IsLiYorkeChaotic (zadehEndograph f) :=
  let t := sko_send_endo_of_pair f hKL h.ne; ⟨t.1.1 h, t.2.1.1 h, t.2.2.1 h⟩
/-- Single nested DC1 pair implies `zadehSkorokhod`, `zadehSendograph`, `zadehEndograph` are
`IsDC1Chaotic`. -/
theorem isDC1Chaotic_zadeh_sko_send_endo_of_pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) (h : IsDC1Pair (hyperMap f) K L) :
    IsDC1Chaotic (zadehSkorokhod f) ∧ IsDC1Chaotic (zadehSendograph f) ∧
      IsDC1Chaotic (zadehEndograph f) :=
  let t := sko_send_endo_of_pair f hKL h.ne; ⟨t.1.2.1 h, t.2.1.2.1 h, t.2.2.2.1 h⟩
/-- Single nested DC1½ pair implies `zadehSkorokhod`, `zadehSendograph`, `zadehEndograph` are
`IsDC1HalfChaotic`. -/
theorem isDC1HalfChaotic_zadeh_sko_send_endo_of_pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) (h : IsDC1HalfPair (hyperMap f) K L) :
    IsDC1HalfChaotic (zadehSkorokhod f) ∧ IsDC1HalfChaotic (zadehSendograph f) ∧
      IsDC1HalfChaotic (zadehEndograph f) :=
  let t := sko_send_endo_of_pair f hKL h.ne; ⟨t.1.2.2.1 h, t.2.1.2.2.1 h, t.2.2.2.2.1 h⟩
/-- Single nested DC2 pair implies `zadehSkorokhod`, `zadehSendograph`, `zadehEndograph` are
`IsDC2Chaotic`. -/
theorem isDC2Chaotic_zadeh_sko_send_endo_of_pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) (h : IsDC2Pair (hyperMap f) K L) :
    IsDC2Chaotic (zadehSkorokhod f) ∧ IsDC2Chaotic (zadehSendograph f) ∧
      IsDC2Chaotic (zadehEndograph f) :=
  let t := sko_send_endo_of_pair f hKL h.ne; ⟨t.1.2.2.2.1 h, t.2.1.2.2.2.1 h, t.2.2.2.2.2.1 h⟩
/-- Single nested DC2½ pair implies `zadehSkorokhod`, `zadehSendograph`, `zadehEndograph` are
`IsDC2HalfChaotic`. -/
theorem isDC2HalfChaotic_zadeh_sko_send_endo_of_pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (hKL : (K : Set X) ⊆ L) (h : IsDC2HalfPair (hyperMap f) K L) :
    IsDC2HalfChaotic (zadehSkorokhod f) ∧ IsDC2HalfChaotic (zadehSendograph f) ∧
      IsDC2HalfChaotic (zadehEndograph f) :=
  let t := sko_send_endo_of_pair f hKL h.ne; ⟨t.1.2.2.2.2.1 h, t.2.1.2.2.2.2.1 h, t.2.2.2.2.2.2.1 h⟩
/-- Single nested MLY pair with bounded iterate distances implies `zadehSkorokhod`,
`zadehSendograph`, and `zadehEndograph` are `IsMeanLiYorkeChaotic`. -/
theorem isMeanLiYorkeChaotic_zadeh_sko_send_endo_of_pair (f : C(X, X))
    {K L : NonemptyCompacts X} (hKL : (K : Set X) ⊆ L) (h : IsMeanLiYorkePair (hyperMap f) K L)
    (hbdd : ∃ r > 0, ∀ j ≥ 1, dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L) ≤ r) :
    IsMeanLiYorkeChaotic (zadehSkorokhod f) ∧ IsMeanLiYorkeChaotic (zadehSendograph f) ∧
      IsMeanLiYorkeChaotic (zadehEndograph f) :=
  let t := sko_send_endo_of_pair f hKL h.ne
  ⟨t.1.2.2.2.2.2 h hbdd, t.2.1.2.2.2.2.2 h hbdd, t.2.2.2.2.2.2.2 h hbdd⟩

/-! ### Remark 3.4(3): Non-nested `LY` and `D2` single-pair amplification via `K ⊔ L` -/

/-- Union-maximum identity for Hausdorff distance on `NonemptyCompacts`:
`dist K₁ K₂ = max (dist (K₁ ⊔ K₂) K₂) (dist K₁ (K₁ ⊔ K₂))`. -/
theorem dist_nonemptyCompacts_eq_max_sup (K₁ K₂ : NonemptyCompacts X) :
    dist K₁ K₂ = max (dist (K₁ ⊔ K₂) K₂) (dist K₁ (K₁ ⊔ K₂)) := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rcases (dist_nonemptyCompacts_le_iff (K₁ ⊔ K₂) K₂ dist_nonneg).mp le_rfl with ⟨h12, _⟩
    rcases (dist_nonemptyCompacts_le_iff K₁ (K₁ ⊔ K₂) dist_nonneg).mp le_rfl with ⟨_, h21⟩
    refine (dist_nonemptyCompacts_le_iff K₁ K₂
      ((dist_nonneg (x := K₁ ⊔ K₂) (y := K₂)).trans (le_max_left _ _))).mpr
        ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · rcases h12 (Set.mem_union_left _ hx) with ⟨y, hy, hxy⟩
      exact ⟨y, hy, hxy.trans (le_max_left _ _)⟩
    · rcases h21 (Set.mem_union_right _ hy) with ⟨x, hx, hyx⟩
      exact ⟨x, hx, hyx.trans (le_max_right _ _)⟩
  · have h := dist_sup_nonemptyCompacts_le K₁ K₂ K₂ K₂
    rw [sup_idem, dist_self, max_eq_left dist_nonneg] at h; exact h
  · have h := dist_sup_nonemptyCompacts_le K₁ K₁ K₁ K₂
    rw [sup_idem, dist_self, max_eq_right dist_nonneg] at h; exact h

private lemma upperNaturalDensity_union_le (A B : Set ℕ) :
    Dynamics.upperNaturalDensity (A ∪ B) ≤
      Dynamics.upperNaturalDensity A + Dynamics.upperNaturalDensity B :=
  (Filter.limsup_le_limsup (Filter.Eventually.of_forall fun N ↦ by
    dsimp only [Pi.add_apply]; rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg N)
    rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def,
      Set.union_inter_distrib_right]
    exact_mod_cast Set.ncard_union_le (A ∩ Set.Icc 1 N) (B ∩ Set.Icc 1 N))
    (Dynamics.isCoboundedUnder_prefixCardIcc_div (A ∪ B))
    (Filter.isBoundedUnder_le_add (Dynamics.isBoundedUnder_prefixCardIcc_div A)
      (Dynamics.isBoundedUnder_prefixCardIcc_div B))).trans (limsup_add_le
    (Filter.isBoundedUnder_of ⟨0, Dynamics.prefixCardIcc_div_nonneg A⟩)
    (Dynamics.isBoundedUnder_prefixCardIcc_div A)
    (Dynamics.isCoboundedUnder_prefixCardIcc_div B) (Dynamics.isBoundedUnder_prefixCardIcc_div B))

/-- Any Li-Yorke pair `(K, L)` for `hyperMap f` yields a nested Li-Yorke pair `(K, K ⊔ L)` or
`(L, K ⊔ L)`. -/
theorem exists_subset_isLiYorkePair_of_isLiYorkePair (f : C(X, X)) {K L : NonemptyCompacts X}
    (h : IsLiYorkePair (hyperMap f) K L) :
    IsLiYorkePair (hyperMap f) K (K ⊔ L) ∨ IsLiYorkePair (hyperMap f) L (K ⊔ L) := by
  obtain ⟨ε, hε, h0, hsup⟩ := isLiYorkePair_iff_exists_modulus.mp h
  have hbound : ∀ A : NonemptyCompacts X, (A = K ∨ A = L) → ∀ j : ℕ,
      dist ((⇑(hyperMap f))^[j] A) ((⇑(hyperMap f))^[j] (K ⊔ L)) ≤
        dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L) := fun A hA j ↦ by
    rw [iterate_hyperMap_sup,
      dist_nonemptyCompacts_eq_max_sup ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L)]
    rcases hA with hAK | hAL
    · rw [hAK]; exact le_max_right _ _
    · rw [hAL, dist_comm ((⇑(hyperMap f))^[j] L) ((⇑(hyperMap f))^[j] K ⊔ (⇑(hyperMap f))^[j] L)]
      exact le_max_left _ _
  have hprox : ∀ A : NonemptyCompacts X, (A = K ∨ A = L) →
      proximalLimInf (hyperMap f) A (K ⊔ L) = 0 := fun A hA ↦ proximalLimInf_eq_zero_iff.mpr
    fun δ hδ ↦ (proximalLimInf_eq_zero_iff.mp h0 δ hδ).mono fun j hj ↦ (hbound A hA j).trans_lt hj
  have hsplit : ∃ᶠ j : ℕ in Filter.atTop,
      ε / 2 < dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] (K ⊔ L)) ∨
      ε / 2 < dist ((⇑(hyperMap f))^[j] L) ((⇑(hyperMap f))^[j] (K ⊔ L)) :=
    ((ofReal_le_asymptoticLimSup_iff hε.le).mp hsup (ε / 2) (half_lt_self hε)).mono fun j hj ↦ by
      rw [dist_nonemptyCompacts_eq_max_sup ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L),
        ← iterate_hyperMap_sup, dist_comm ((⇑(hyperMap f))^[j] (K ⊔ L)) ((⇑(hyperMap f))^[j] L)]
        at hj
      exact (lt_max_iff.mp hj).symm
  rcases Filter.frequently_or_distrib.mp hsplit with hK | hL
  · exact Or.inl ⟨hprox K (Or.inl rfl), pos_asymptoticLimSup_iff.mpr
      ⟨ε / 2, half_pos hε, hK.mono fun _ hj ↦ hj.le⟩⟩
  · exact Or.inr ⟨hprox L (Or.inr rfl), pos_asymptoticLimSup_iff.mpr
      ⟨ε / 2, half_pos hε, hL.mono fun _ hj ↦ hj.le⟩⟩

/-- Any DC2 pair `(K, L)` for `hyperMap f` yields a nested DC2 pair `(K, K ⊔ L)` or
`(L, K ⊔ L)`. -/
theorem exists_subset_isDC2Pair_of_isDC2Pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (h : IsDC2Pair (hyperMap f) K L) :
    IsDC2Pair (hyperMap f) K (K ⊔ L) ∨ IsDC2Pair (hyperMap f) L (K ⊔ L) := by
  obtain ⟨ε, hε, hε1, hlow, hupp⟩ := h; let M := K ⊔ L
  let A (δ : ℝ) := {j | 1 ≤ j ∧ dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] M) < δ}
  let B (δ : ℝ) := {j | 1 ≤ j ∧ dist ((⇑(hyperMap f))^[j] L) ((⇑(hyperMap f))^[j] M) < δ}
  let C (δ : ℝ) := {j | 1 ≤ j ∧ dist ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L) < δ}
  have hC_eq : ∀ δ : ℝ, C δ = A δ ∩ B δ := fun δ ↦ by
    ext j; simp only [C, A, B, Set.mem_ofPred_eq, Set.mem_inter_iff, M, iterate_hyperMap_sup,
      dist_nonemptyCompacts_eq_max_sup ((⇑(hyperMap f))^[j] K) ((⇑(hyperMap f))^[j] L),
      dist_comm ((⇑(hyperMap f))^[j] _ ⊔ _), max_lt_iff]; tauto
  have huppA : ∀ δ > 0, upperDistFun (hyperMap f) K M δ = 1 := fun δ hδ ↦
    le_antisymm (upperDistFun_le_one _ _ _ _) ((hupp δ hδ).symm.trans_le
      (Dynamics.upperNaturalDensity_mono (show C δ ⊆ A δ from by rw [hC_eq δ]; exact
        Set.inter_subset_left)))
  have huppB : ∀ δ > 0, upperDistFun (hyperMap f) L M δ = 1 := fun δ hδ ↦
    le_antisymm (upperDistFun_le_one _ _ _ _) ((hupp δ hδ).symm.trans_le
      (Dynamics.upperNaturalDensity_mono (show C δ ⊆ B δ from by rw [hC_eq δ]; exact
        Set.inter_subset_right)))
  have hsum : ε ≤ Dynamics.upperNaturalDensity (Set.Ici 1 \ A ε) +
      Dynamics.upperNaturalDensity (Set.Ici 1 \ B ε) :=
    (show ε ≤ Dynamics.upperNaturalDensity (Set.Ici 1 \ C ε) from by
      rw [upperNaturalDensity_Ici_one_diff]; exact le_sub_comm.mp hlow).trans
      (by rw [show Set.Ici 1 \ C ε = (Set.Ici 1 \ A ε) ∪ (Set.Ici 1 \ B ε) from by
        rw [hC_eq ε, Set.sdiff_inter]]; exact upperNaturalDensity_union_le _ _)
  rcases le_or_gt (ε / 2) (Dynamics.upperNaturalDensity (Set.Ici 1 \ A ε)) with hA | hA
  · refine Or.inl ⟨ε / 2, half_pos hε, by linarith, (lowerDistFun_mono (hyperMap f) K M
      (half_le_self hε.le)).trans ?_, huppA⟩
    rw [lowerDistFun_def]; change lowerNaturalDensity (A ε) ≤ 1 - ε / 2
    have hd := upperNaturalDensity_Ici_one_diff (A ε); linarith
  · refine Or.inr ⟨ε / 2, half_pos hε, by linarith, (lowerDistFun_mono (hyperMap f) L M
      (half_le_self hε.le)).trans ?_, huppB⟩
    rw [lowerDistFun_def]; change lowerNaturalDensity (B ε) ≤ 1 - ε / 2
    have hd := upperNaturalDensity_Ici_one_diff (B ε); linarith

/-- Unconditional single-pair `LY` amplification on all four fuzzy hyperspaces. -/
theorem isLiYorkeChaotic_fuzzy_of_any_pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (h : IsLiYorkePair (hyperMap f) K L) :
    IsUniformLiYorkeChaotic (zadehSup f) ∧ IsLiYorkeChaotic (zadehSkorokhod f) ∧
      IsLiYorkeChaotic (zadehSendograph f) ∧ IsLiYorkeChaotic (zadehEndograph f) := by
  rcases exists_subset_isLiYorkePair_of_isLiYorkePair f h with hK | hL
  · exact ⟨isUniformLiYorkeChaotic_zadehSup_of_pair f Set.subset_union_left hK,
      isLiYorkeChaotic_zadeh_sko_send_endo_of_pair f Set.subset_union_left hK⟩
  · exact ⟨isUniformLiYorkeChaotic_zadehSup_of_pair f Set.subset_union_right hL,
      isLiYorkeChaotic_zadeh_sko_send_endo_of_pair f Set.subset_union_right hL⟩

/-- Unconditional single-pair `DC2` amplification on all four fuzzy hyperspaces. -/
theorem isDC2Chaotic_fuzzy_of_any_pair (f : C(X, X)) {K L : NonemptyCompacts X}
    (h : IsDC2Pair (hyperMap f) K L) :
    IsUniformDC2Chaotic (zadehSup f) ∧ IsDC2Chaotic (zadehSkorokhod f) ∧
      IsDC2Chaotic (zadehSendograph f) ∧ IsDC2Chaotic (zadehEndograph f) := by
  rcases exists_subset_isDC2Pair_of_isDC2Pair f h with hK | hL
  · exact ⟨isUniformDC2Chaotic_zadehSup_of_pair f Set.subset_union_left hK,
      isDC2Chaotic_zadeh_sko_send_endo_of_pair f Set.subset_union_left hK⟩
  · exact ⟨isUniformDC2Chaotic_zadehSup_of_pair f Set.subset_union_right hL,
      isDC2Chaotic_zadeh_sko_send_endo_of_pair f Set.subset_union_right hL⟩

end Theorem33AndRemark34


end Papers.arxiv_2510_20240
