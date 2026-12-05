module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswaldo Rio Branco de Oliveira, "The Change
   of Variable Formula Integrals, do they have equal value?", arXiv:2502.12679,
   https://arxiv.org/abs/2502.12679. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Oswaldo Rio Branco de Oliveira,
"The Change of Variable Formula Integrals, do they have equal value?",
arXiv:2502.12679 (v5), https://arxiv.org/abs/2502.12679.
Original paper copyright (c) 2025 Oswaldo Rio Branco de Oliveira, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2502_12679/README.md.
-/

public import Mathlib.Topology.Instances.EReal.Lemmas
public import Papers.arxiv_2502_12679.ChangeOfVariablesSecond

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Improper Riemann Integrals and Change of Variable on Open Intervals

This module formalizes Section 8 (Change of variable for improper integrals) of Oswaldo Rio Branco
de Oliveira, *The Change of Variable Formula Integrals, do they have equal value?*
(`arXiv:2502.12679v5`), proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_12679.erealIoo`: the open real interval
  $(a, b) = \{x \in \mathbb{R} \mid a < x < b\}$
  for extended real endpoints $a, b \in \overline{\mathbb{R}} = [-\infty, +\infty]$.
* `Papers.arxiv_2502_12679.HasImproperRiemannIntegralOn`,
  `Papers.arxiv_2502_12679.ImproperRiemannIntegrableOn`,
  `Papers.arxiv_2502_12679.improperRiemannIntegral`: improper Riemann integrability and
  improper Riemann integral on arbitrary bounded or unbounded open intervals $(a, b)$.
* `Papers.arxiv_2502_12679.hasImproperRiemannIntegralOn_of_isRiemannIntegrableOn`: bridge from
  proper Riemann integrability on a bounded interval $[a_0, b_0]$ ($a_0 < b_0$) to improper
  Riemann integrability on $(a_0, b_0)$ with the same integral value.
* `Papers.arxiv_2502_12679.changeOfVariable_improperRiemannIntegral`: Corollary `\label{C3}` —
  change of variable for improper Riemann integrals on arbitrary open intervals
  $\varphi : (\alpha, \beta) \to (a, b)$ with boundary limits $\lim_{t \to \alpha^+} \varphi(t) = a$
  and $\lim_{t \to \beta^-} \varphi(t) = b$, along with specializations when one side is properly
  Riemann integrable on a bounded interval.
-/

open MeasureTheory Filter Topology Set

namespace Papers.arxiv_2502_12679

public section

/-- The open real interval `(a, b) = {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}` for extended real
endpoints `a, b : EReal`. -/
@[expose] def erealIoo (a b : EReal) : Set ℝ :=
  {x : ℝ | a < (x : EReal) ∧ (x : EReal) < b}

@[simp]
theorem mem_erealIoo {a b : EReal} {x : ℝ} :
    x ∈ erealIoo a b ↔ a < (x : EReal) ∧ (x : EReal) < b :=
  Iff.rfl

theorem erealIoo_ordConnected (a b : EReal) : (erealIoo a b).OrdConnected where
  out' _ hx _ hy _ hz :=
    ⟨lt_of_lt_of_le hx.1 (EReal.coe_le_coe_iff.mpr hz.1),
     lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hz.2) hy.2⟩

theorem isOpen_erealIoo (a b : EReal) : IsOpen (erealIoo a b) :=
  (isOpen_lt continuous_const (EReal.continuous_coe_iff.mpr continuous_id)).inter
    (isOpen_lt (EReal.continuous_coe_iff.mpr continuous_id) continuous_const)

/-- `HasImproperRiemannIntegralOn f a b L` holds when `f : ℝ → ℝ` is Riemann integrable on every
closed bounded subinterval `[u, v] ⊆ erealIoo a b` (`u ≤ v`) and `∫ x in u..v, f x → L` as
`u → a⁺` and `v → b⁻` inside `ℝ`. -/
@[expose] def HasImproperRiemannIntegralOn (f : ℝ → ℝ) (a b : EReal) (L : ℝ) : Prop :=
  (∀ u v : ℝ, u ∈ erealIoo a b → v ∈ erealIoo a b → u ≤ v → IsRiemannIntegrableOn f u v) ∧
    Tendsto (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, f x)
      (comap (fun x : ℝ ↦ (x : EReal)) (𝓝[>] a) ×ˢ comap (fun x : ℝ ↦ (x : EReal)) (𝓝[<] b))
      (𝓝 L)

theorem hasImproperRiemannIntegralOn_def (f : ℝ → ℝ) (a b : EReal) (L : ℝ) :
    HasImproperRiemannIntegralOn f a b L =
      ((∀ u v : ℝ, u ∈ erealIoo a b → v ∈ erealIoo a b → u ≤ v → IsRiemannIntegrableOn f u v) ∧
        Tendsto (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, f x)
          (comap (fun x : ℝ ↦ (x : EReal)) (𝓝[>] a) ×ˢ
            comap (fun x : ℝ ↦ (x : EReal)) (𝓝[<] b))
          (𝓝 L)) :=
  rfl

theorem hasImproperRiemannIntegralOn_iff {f : ℝ → ℝ} {a b : EReal} {L : ℝ} :
    HasImproperRiemannIntegralOn f a b L ↔
      (∀ u v : ℝ, u ∈ erealIoo a b → v ∈ erealIoo a b → u ≤ v → IsRiemannIntegrableOn f u v) ∧
        Tendsto (fun p : ℝ × ℝ ↦ ∫ x in p.1..p.2, f x)
          (comap (fun x : ℝ ↦ (x : EReal)) (𝓝[>] a) ×ˢ
            comap (fun x : ℝ ↦ (x : EReal)) (𝓝[<] b))
          (𝓝 L) :=
  Iff.rfl

/-- `ImproperRiemannIntegrableOn f a b` asserts that `f` admits a finite improper Riemann integral
on the extended-real open interval `(a, b)`. -/
@[expose] def ImproperRiemannIntegrableOn (f : ℝ → ℝ) (a b : EReal) : Prop :=
  ∃ L : ℝ, HasImproperRiemannIntegralOn f a b L

theorem improperRiemannIntegrableOn_def (f : ℝ → ℝ) (a b : EReal) :
    ImproperRiemannIntegrableOn f a b = ∃ L : ℝ, HasImproperRiemannIntegralOn f a b L :=
  rfl

theorem improperRiemannIntegrableOn_iff {f : ℝ → ℝ} {a b : EReal} :
    ImproperRiemannIntegrableOn f a b ↔ ∃ L : ℝ, HasImproperRiemannIntegralOn f a b L :=
  Iff.rfl

/-- The improper Riemann integral of `f` on `(a, b)` (`0` if not improper Riemann integrable). -/
noncomputable def improperRiemannIntegral (f : ℝ → ℝ) (a b : EReal) : ℝ := by
  classical
  exact if h : ImproperRiemannIntegrableOn f a b then Classical.choose h else 0

private lemma exists_approx_seqs_erealIoo {α β : EReal} (hαβ : α < β) :
    ∃ (u v : ℕ → ℝ),
      (∀ n : ℕ, u n ∈ erealIoo α β) ∧
      (∀ n : ℕ, v n ∈ erealIoo α β) ∧
      (∀ n : ℕ, u n ≤ v n) ∧
      Tendsto u atTop (comap (fun t : ℝ ↦ (t : EReal)) (𝓝[>] α)) ∧
      Tendsto v atTop (comap (fun t : ℝ ↦ (t : EReal)) (𝓝[<] β)) := by
  obtain ⟨mE, hm1, hm2⟩ := exists_between hαβ
  have hm_ne_bot : mE ≠ ⊥ := ne_of_gt (lt_of_le_of_lt bot_le hm1)
  have hm_ne_top : mE ≠ ⊤ := ne_of_lt (lt_of_lt_of_le hm2 le_top)
  let m : ℝ := mE.toReal
  have hm_coe : (m : EReal) = mE := EReal.coe_toReal hm_ne_top hm_ne_bot
  rw [← hm_coe] at hm1 hm2
  have hα_ne_top : α ≠ ⊤ := ne_of_lt (lt_trans hm1 (EReal.coe_lt_top m))
  have hβ_ne_bot : β ≠ ⊥ := ne_of_gt (lt_trans (EReal.bot_lt_coe m) hm2)
  let u : ℕ → ℝ := fun n ↦
    if α = ⊥ then m - ((n : ℝ) + 1)
    else α.toReal + (m - α.toReal) / ((n : ℝ) + 2)
  let v : ℕ → ℝ := fun n ↦
    if β = ⊤ then m + ((n : ℝ) + 1)
    else β.toReal - (β.toReal - m) / ((n : ℝ) + 2)
  have hu_le_m : ∀ n : ℕ, u n ≤ m := by
    intro n
    dsimp only [u]
    split_ifs with hbot
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · have hα_coe : (α.toReal : EReal) = α := EReal.coe_toReal hα_ne_top hbot
      have hαm : α.toReal < m := EReal.coe_lt_coe_iff.mp (hα_coe.symm ▸ hm1)
      have hdiv_le : (m - α.toReal) / ((n : ℝ) + 2) ≤ m - α.toReal :=
        div_le_self (sub_nonneg.mpr hαm.le) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
  have hm_le_v : ∀ n : ℕ, m ≤ v n := by
    intro n
    dsimp only [v]
    split_ifs with htop
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · have hβ_coe : (β.toReal : EReal) = β := EReal.coe_toReal htop hβ_ne_bot
      have hmβ : m < β.toReal := EReal.coe_lt_coe_iff.mp (hβ_coe.symm ▸ hm2)
      have hdiv_le : (β.toReal - m) / ((n : ℝ) + 2) ≤ β.toReal - m :=
        div_le_self (sub_nonneg.mpr hmβ.le) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith
  have hu_gt_α : ∀ n : ℕ, α < (u n : EReal) := by
    intro n
    dsimp only [u]
    split_ifs with hbot
    · rw [hbot]; exact EReal.bot_lt_coe _
    · have hα_coe : (α.toReal : EReal) = α := EReal.coe_toReal hα_ne_top hbot
      have hαm : α.toReal < m := EReal.coe_lt_coe_iff.mp (hα_coe.symm ▸ hm1)
      rw [← hα_coe, EReal.coe_lt_coe_iff]
      have hpos : 0 < (m - α.toReal) / ((n : ℝ) + 2) :=
        div_pos (sub_pos.mpr hαm) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      simp only [EReal.toReal_coe]
      linarith
  have hv_lt_β : ∀ n : ℕ, (v n : EReal) < β := by
    intro n
    dsimp only [v]
    split_ifs with htop
    · rw [htop]; exact EReal.coe_lt_top _
    · have hβ_coe : (β.toReal : EReal) = β := EReal.coe_toReal htop hβ_ne_bot
      have hmβ : m < β.toReal := EReal.coe_lt_coe_iff.mp (hβ_coe.symm ▸ hm2)
      rw [← hβ_coe, EReal.coe_lt_coe_iff]
      have hpos : 0 < (β.toReal - m) / ((n : ℝ) + 2) :=
        div_pos (sub_pos.mpr hmβ) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      simp only [EReal.toReal_coe]
      linarith
  have hu_tend : Tendsto u atTop (comap (fun t : ℝ ↦ (t : EReal)) (𝓝[>] α)) := by
    rw [tendsto_comap_iff, tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hu_gt_α⟩
    change Tendsto (fun n : ℕ ↦ ((u n : ℝ) : EReal)) atTop (𝓝 α)
    by_cases hbot : α = ⊥
    · have hu_eq : (fun n : ℕ ↦ ((u n : ℝ) : EReal)) =
          fun n : ℕ ↦ ((m - ((n : ℝ) + 1) : ℝ) : EReal) := by
        ext n; simp [u, hbot]
      rw [hu_eq, hbot, tendsto_order]
      refine ⟨fun _ h ↦ False.elim (not_lt_bot h), fun y hy ↦ ?_⟩
      by_cases hy_top : y = ⊤
      · subst hy_top; exact Eventually.of_forall fun _ ↦ EReal.coe_lt_top _
      · have hy_coe : (y.toReal : EReal) = y := EReal.coe_toReal hy_top hy.ne'
        obtain ⟨N, hN⟩ := exists_nat_gt (m - y.toReal)
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [← hy_coe, EReal.coe_lt_coe_iff]
        have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
    · have hα_coe : (α.toReal : EReal) = α := EReal.coe_toReal hα_ne_top hbot
      have hu_eq : (fun n : ℕ ↦ ((u n : ℝ) : EReal)) =
          fun n : ℕ ↦ ((α.toReal + (m - α.toReal) / ((n : ℝ) + 2) : ℝ) : EReal) := by
        ext n; simp [u, hbot]
      rw [hu_eq, ← hα_coe]
      simp only [EReal.toReal_coe]
      refine (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp ?_
      have hdiv_tend : Tendsto (fun n : ℕ ↦ (m - α.toReal) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      convert (tendsto_const_nhds (x := α.toReal)).add hdiv_tend using 2
      rw [add_zero]
      rfl
  have hv_tend : Tendsto v atTop (comap (fun t : ℝ ↦ (t : EReal)) (𝓝[<] β)) := by
    rw [tendsto_comap_iff, tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall hv_lt_β⟩
    change Tendsto (fun n : ℕ ↦ ((v n : ℝ) : EReal)) atTop (𝓝 β)
    by_cases htop : β = ⊤
    · have hv_eq : (fun n : ℕ ↦ ((v n : ℝ) : EReal)) =
          fun n : ℕ ↦ ((m + ((n : ℝ) + 1) : ℝ) : EReal) := by
        ext n; simp [v, htop]
      rw [hv_eq, htop, tendsto_order]
      refine ⟨fun y hy ↦ ?_, fun _ h ↦ False.elim (not_top_lt h)⟩
      by_cases hy_bot : y = ⊥
      · subst hy_bot; exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
      · have hy_coe : (y.toReal : EReal) = y := EReal.coe_toReal hy.ne hy_bot
        obtain ⟨N, hN⟩ := exists_nat_gt (y.toReal - m)
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [← hy_coe, EReal.coe_lt_coe_iff]
        have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
        linarith
    · have hβ_coe : (β.toReal : EReal) = β := EReal.coe_toReal htop hβ_ne_bot
      have hv_eq : (fun n : ℕ ↦ ((v n : ℝ) : EReal)) =
          fun n : ℕ ↦ ((β.toReal - (β.toReal - m) / ((n : ℝ) + 2) : ℝ) : EReal) := by
        ext n; simp [v, htop]
      rw [hv_eq, ← hβ_coe]
      simp only [EReal.toReal_coe]
      refine (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp ?_
      have hdiv_tend : Tendsto (fun n : ℕ ↦ (β.toReal - m) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      convert (tendsto_const_nhds (x := β.toReal)).sub hdiv_tend using 2
      rw [sub_zero]
      rfl
  exact ⟨u, v,
    fun n ↦ ⟨hu_gt_α n, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr (hu_le_m n)) hm2⟩,
    fun n ↦ ⟨lt_of_lt_of_le hm1 (EReal.coe_le_coe_iff.mpr (hm_le_v n)), hv_lt_β n⟩,
    fun n ↦ (hu_le_m n).trans (hm_le_v n), hu_tend, hv_tend⟩

/-- Uniqueness of the improper Riemann integral on a nonempty open interval `(a, b)` (`a < b`). -/
theorem HasImproperRiemannIntegralOn.unique {f : ℝ → ℝ} {a b : EReal} (hab : a < b) {L₁ L₂ : ℝ}
    (h₁ : HasImproperRiemannIntegralOn f a b L₁) (h₂ : HasImproperRiemannIntegralOn f a b L₂) :
    L₁ = L₂ := by
  obtain ⟨u, v, _, _, _, hu_tend, hv_tend⟩ := exists_approx_seqs_erealIoo hab
  exact tendsto_nhds_unique (h₁.2.comp (hu_tend.prodMk hv_tend))
    (h₂.2.comp (hu_tend.prodMk hv_tend))

theorem HasImproperRiemannIntegralOn.improperRiemannIntegral_eq {f : ℝ → ℝ} {a b : EReal}
    (hab : a < b) {L : ℝ} (h : HasImproperRiemannIntegralOn f a b L) :
    improperRiemannIntegral f a b = L := by
  have hint : ImproperRiemannIntegrableOn f a b := ⟨L, h⟩
  dsimp only [improperRiemannIntegral]
  rw [dite_eq_left hint]
  exact (Classical.choose_spec hint).unique hab h

theorem ImproperRiemannIntegrableOn.hasImproperRiemannIntegralOn {f : ℝ → ℝ} {a b : EReal}
    (h : ImproperRiemannIntegrableOn f a b) :
    HasImproperRiemannIntegralOn f a b (improperRiemannIntegral f a b) := by
  dsimp only [improperRiemannIntegral]
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-- Every function `f` that is Riemann integrable on a bounded interval `[a₀, b₀]` (`a₀ < b₀`) is
improper Riemann integrable on `(a₀, b₀)` with the same integral value. -/
theorem hasImproperRiemannIntegralOn_of_isRiemannIntegrableOn {f : ℝ → ℝ} {a₀ b₀ : ℝ}
    (hab : a₀ < b₀) (hf : IsRiemannIntegrableOn f a₀ b₀) :
    HasImproperRiemannIntegralOn f (a₀ : EReal) (b₀ : EReal) (∫ x in a₀..b₀, f x) := by
  refine ⟨?_, ?_⟩
  · intro u v hu hv _
    rw [mem_erealIoo, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff] at hu hv
    exact hf.mono hu.1.le hv.2.le
  · have hprim_cont :=
      (intervalIntegral.continuousOn_primitive
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp
          (hf.intervalIntegrable hab.le))).congr
            fun _ hy ↦ intervalIntegral.integral_of_le hy.1
    have hcomap_a : Tendsto id (comap (fun x : ℝ ↦ (x : EReal)) (𝓝[>] (a₀ : EReal)))
        (𝓝[Icc a₀ b₀] a₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : comap (fun x : ℝ ↦ (x : EReal)) (𝓝[>] (a₀ : EReal)) ≤
            comap (fun x : ℝ ↦ (x : EReal)) (𝓝 (a₀ : EReal)) :=
          comap_mono nhdsWithin_le_nhds
        have h2 : comap (fun x : ℝ ↦ (x : EReal)) (𝓝 (a₀ : EReal)) = 𝓝 a₀ :=
          (EReal.isEmbedding_coe.nhds_eq_comap a₀).symm
        exact h1.trans_eq h2
      · have hmem : Ioo (a₀ : EReal) (b₀ : EReal) ∈ 𝓝[>] (a₀ : EReal) :=
          Ioo_mem_nhdsGT (EReal.coe_lt_coe_iff.mpr hab)
        filter_upwards [preimage_mem_comap hmem] with x hx
        rw [mem_preimage, mem_Ioo, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff] at hx
        exact ⟨hx.1.le, hx.2.le⟩
    have hcomap_b : Tendsto id (comap (fun x : ℝ ↦ (x : EReal)) (𝓝[<] (b₀ : EReal)))
        (𝓝[Icc a₀ b₀] b₀) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h1 : comap (fun x : ℝ ↦ (x : EReal)) (𝓝[<] (b₀ : EReal)) ≤
            comap (fun x : ℝ ↦ (x : EReal)) (𝓝 (b₀ : EReal)) :=
          comap_mono nhdsWithin_le_nhds
        have h2 : comap (fun x : ℝ ↦ (x : EReal)) (𝓝 (b₀ : EReal)) = 𝓝 b₀ :=
          (EReal.isEmbedding_coe.nhds_eq_comap b₀).symm
        exact h1.trans_eq h2
      · have hmem : Ioo (a₀ : EReal) (b₀ : EReal) ∈ 𝓝[<] (b₀ : EReal) :=
          Ioo_mem_nhdsLT (EReal.coe_lt_coe_iff.mpr hab)
        filter_upwards [preimage_mem_comap hmem] with x hx
        rw [mem_preimage, mem_Ioo, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff] at hx
        exact ⟨hx.1.le, hx.2.le⟩
    have h1 : Tendsto (fun p : ℝ × ℝ ↦ ∫ x in a₀..p.2, f x)
        (comap (fun x : ℝ ↦ (x : EReal)) (𝓝[>] (a₀ : EReal)) ×ˢ
          comap (fun x : ℝ ↦ (x : EReal)) (𝓝[<] (b₀ : EReal)))
        (𝓝 (∫ x in a₀..b₀, f x)) :=
      ((hprim_cont b₀ (right_mem_Icc.mpr hab.le)).tendsto.comp hcomap_b).comp tendsto_snd
    have h2 : Tendsto (fun p : ℝ × ℝ ↦ ∫ x in a₀..p.1, f x)
        (comap (fun x : ℝ ↦ (x : EReal)) (𝓝[>] (a₀ : EReal)) ×ˢ
          comap (fun x : ℝ ↦ (x : EReal)) (𝓝[<] (b₀ : EReal)))
        (𝓝 (∫ x in a₀..a₀, f x)) :=
      ((hprim_cont a₀ (left_mem_Icc.mpr hab.le)).tendsto.comp hcomap_a).comp tendsto_fst
    have heq : ∀ᶠ p : ℝ × ℝ in
        comap (fun x : ℝ ↦ (x : EReal)) (𝓝[>] (a₀ : EReal)) ×ˢ
          comap (fun x : ℝ ↦ (x : EReal)) (𝓝[<] (b₀ : EReal)),
        ∫ x in p.1..p.2, f x = (∫ x in a₀..p.2, f x) - (∫ x in a₀..p.1, f x) := by
      have ha_mem : Ioo (a₀ : EReal) (b₀ : EReal) ∈ 𝓝[>] (a₀ : EReal) :=
        Ioo_mem_nhdsGT (EReal.coe_lt_coe_iff.mpr hab)
      have hb_mem : Ioo (a₀ : EReal) (b₀ : EReal) ∈ 𝓝[<] (b₀ : EReal) :=
        Ioo_mem_nhdsLT (EReal.coe_lt_coe_iff.mpr hab)
      filter_upwards [Filter.prod_mem_prod (preimage_mem_comap ha_mem)
        (preimage_mem_comap hb_mem)] with p hp
      rw [mem_prod, mem_preimage, mem_preimage, mem_Ioo, mem_Ioo,
        EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff,
        EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff] at hp
      have hp1_mem : p.1 ∈ uIcc a₀ b₀ := by
        rw [uIcc_of_le hab.le]; exact ⟨hp.1.1.le, hp.1.2.le⟩
      have hp2_mem : p.2 ∈ uIcc a₀ b₀ := by
        rw [uIcc_of_le hab.le]; exact ⟨hp.2.1.le, hp.2.2.le⟩
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        ((hf.intervalIntegrable hab.le).mono_set (uIcc_subset_uIcc left_mem_uIcc hp1_mem))
        ((hf.intervalIntegrable hab.le).mono_set (uIcc_subset_uIcc hp1_mem hp2_mem))
      linarith
    rw [tendsto_congr' heq]
    simpa using h1.sub h2

/-- **Change of Variable Theorem for Improper Riemann Integrals**:
let `a < b` and `α < β` in `EReal`, and let `φ : ℝ → ℝ` be differentiable on `(α, β)` mapping
`(α, β)` into `(a, b)` with one-sided boundary limits `φ(t) → a⁺` as `t → α⁺` and `φ(t) → b⁻`
as `t → β⁻`. If `f` has improper Riemann integral `L₁` on `(a, b)` and `(f ∘ φ) * deriv φ` has
improper Riemann integral `L₂` on `(α, β)`, then `L₁ = L₂`. -/
theorem changeOfVariable_improperRiemannIntegral {a b α β : EReal} (hab : a < b) (hαβ : α < β)
    {f φ : ℝ → ℝ}
    (hφ_diff : DifferentiableOn ℝ φ (erealIoo α β))
    (hφ_maps : MapsTo φ (erealIoo α β) (erealIoo a b))
    (hφ_left : Tendsto (fun t : ℝ ↦ (φ t : EReal))
      (comap (fun t : ℝ ↦ (t : EReal)) (𝓝[>] α)) (𝓝[>] a))
    (hφ_right : Tendsto (fun t : ℝ ↦ (φ t : EReal))
      (comap (fun t : ℝ ↦ (t : EReal)) (𝓝[<] β)) (𝓝[<] b))
    {L₁ L₂ : ℝ}
    (hf : HasImproperRiemannIntegralOn f a b L₁)
    (hprod : HasImproperRiemannIntegralOn (fun t ↦ f (φ t) * deriv φ t) α β L₂) :
    L₁ = L₂ := by
  obtain ⟨u, v, hu_mem, hv_mem, huv, hu_tend, hv_tend⟩ := exists_approx_seqs_erealIoo hαβ
  have hf_ae : ∀ᵐ x ∂volume, x ∈ erealIoo a b → ContinuousWithinAt f (erealIoo a b) x := by
    obtain ⟨p, q, hp_mem, hq_mem, hpq, hp_tend, hq_tend⟩ := exists_approx_seqs_erealIoo hab
    have hall : ∀ᵐ x ∂volume, ∀ n : ℕ, x ∈ Ioo (p n) (q n) → ContinuousAt f x := by
      rw [ae_all_iff]
      intro n
      rcases (hpq n).eq_or_lt with heq | hlt
      · refine Eventually.of_forall fun x hx ↦ ?_
        rw [heq, Ioo_self] at hx
        exact False.elim hx
      · exact ae_continuousAt_Ioo_of_isRiemannIntegrableOn hlt
          (hf.1 (p n) (q n) (hp_mem n) (hq_mem n) hlt.le)
    filter_upwards [hall] with x hx hx_ab
    have hev_p : ∀ᶠ n in atTop, p n < x :=
      ((tendsto_nhdsWithin_iff.mp (tendsto_comap_iff.mp hp_tend)).1.eventually
        (Iio_mem_nhds hx_ab.1)).mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
    have hev_q : ∀ᶠ n in atTop, x < q n :=
      ((tendsto_nhdsWithin_iff.mp (tendsto_comap_iff.mp hq_tend)).1.eventually
        (Ioi_mem_nhds hx_ab.2)).mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
    obtain ⟨n, hpn, hnq⟩ := (hev_p.and hev_q).exists
    exact (hx n ⟨hpn, hnq⟩).continuousWithinAt
  have hid_n : ∀ n : ℕ,
      ∫ x in φ (u n)..φ (v n), f x = ∫ t in u n..v n, f (φ t) * deriv φ t := by
    intro n
    have hsub_αβ : Icc (u n) (v n) ⊆ erealIoo α β :=
      (erealIoo_ordConnected α β).out (hu_mem n) (hv_mem n)
    have hJ_sub : Icc (min (φ (u n)) (φ (v n))) (max (φ (u n)) (φ (v n))) ⊆ erealIoo a b :=
      (erealIoo_ordConnected a b).uIcc_subset (hφ_maps (hu_mem n)) (hφ_maps (hv_mem n))
    have hfJ : IsRiemannIntegrableOn f (min (φ (u n)) (φ (v n))) (max (φ (u n)) (φ (v n))) :=
      hf.1 _ _ (hJ_sub (left_mem_Icc.mpr min_le_max))
        (hJ_sub (right_mem_Icc.mpr min_le_max)) min_le_max
    exact changeOfVariable_of_ae_continuousWithinAt (erealIoo_ordConnected a b) (huv n)
      hf_ae hfJ (hφ_diff.continuousOn.mono hsub_αβ) (hφ_maps.mono_left hsub_αβ)
      (hφ_diff.mono (Ioo_subset_Icc_self.trans hsub_αβ))
      (hprod.1 (u n) (v n) (hu_mem n) (hv_mem n) (huv n))
  have hlim_rhs : Tendsto (fun n ↦ ∫ t in u n..v n, f (φ t) * deriv φ t) atTop (𝓝 L₂) :=
    hprod.2.comp (hu_tend.prodMk hv_tend)
  have hφu_tend : Tendsto (fun n ↦ φ (u n)) atTop
      (comap (fun x : ℝ ↦ (x : EReal)) (𝓝[>] a)) :=
    tendsto_comap_iff.mpr (hφ_left.comp hu_tend)
  have hφv_tend : Tendsto (fun n ↦ φ (v n)) atTop
      (comap (fun x : ℝ ↦ (x : EReal)) (𝓝[<] b)) :=
    tendsto_comap_iff.mpr (hφ_right.comp hv_tend)
  have hlim_lhs : Tendsto (fun n ↦ ∫ x in φ (u n)..φ (v n), f x) atTop (𝓝 L₁) :=
    hf.2.comp (hφu_tend.prodMk hφv_tend)
  simp_rw [hid_n] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

end

end Papers.arxiv_2502_12679
