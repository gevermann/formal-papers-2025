module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vladimir Manuilov (V. Manuilov), "Inverse semigroup of metrics on a double is fundamental",
arXiv:2512.14918v1 (2025), https://arxiv.org/abs/2512.14918v1. Original paper copyright (c) 2025
Vladimir Manuilov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Topology.ContinuousMap.Basic
public import Papers.arxiv_2512_14918.DoubleMetric

/-!
# Partial Order on Continuous `[0, ∞)`-Valued Functions and Unbounded Sequence Extraction

Formalization of the dominance preorder $f \preceq g$ on the algebra $C_+(Z)$ of continuous
$[0, \infty)$-valued functions on a metric space $Z$, the repaired divergence criterion when
$f \preceq g$ fails (`\label{lem1}`, together with a counterexample to the literal statement
without a positive lower bound on $f$), and its specialization to metrics on a double
(`\label{C}`, `arXiv:2512.14918v1`, lines 152--178).

## Main declarations

- `OrderCriterion.FunctionLE`: dominance preorder $f \preceq g$ on `C(Z, Set.Ici (0 : ℝ))`, defined
  by $\exists \varphi : [0, \infty) \simeq_t [0, \infty),\; \forall z \in Z,\;
  \varphi(g(z)) \le f(z)$.
- `OrderCriterion.not_functionLE_counterexample_zero_one`,
  `OrderCriterion.not_functionLE_counterexample_pos`: counterexamples on `Z = ℝ` showing that
  `\label{lem1}` does not hold as stated without a uniform positive lower bound on $f$ (even when
  $f(z) > 0$ for all $z \in Z$).
- `OrderCriterion.exists_tendsto_atTop_and_bdd_of_not_functionLE`: repaired Lemma 1
  establishing that if $f$ has a uniform positive lower bound and $\neg (f \preceq g)$, then there
  exist a sequence $(z_n)_{n \in \mathbb{N}}$ in $Z$ and $C > 0$ with $g(z_n) \to \infty$ and
  $\sup_{n \in \mathbb{N}} f(z_n) < C$.
- `DoubleMetric.crossContinuousMap`: continuous `[0, ∞)`-valued map on `X × X` induced by a double
  metric `d ∈ \mathcal{M}(X)`.
- `DoubleMetric.exists_unbounded_sequences_of_not_naturalLE`: Corollary 2 extracting
  unbounded sequences $(x_n)_{n \in \mathbb{N}}$ and $(y_n)_{n \in \mathbb{N}}$ in $X$ and $C > 0$
  with $c(x_n, y_n') \to \infty$ and $\sup_{n \in \mathbb{N}} b(x_n, y_n') < C$ whenever
  $\neg ([b] \preceq [c])$ in $M(X)$ (equivalently $\neg (b \preceq c)$ in $C_+(X \times X)$),
  together with `DoubleMetric.not_naturalLE_one_zeroAt_real` showing the literal swapped hypothesis
  $\neg ([c] \preceq [b])$ fails on $X = \mathbb{R}$.

## Source correspondence

- `Semigroup_fundamental.tex` (`arXiv:2512.14918v1`):
  - Line 152: `OrderCriterion.FunctionLE` ($f \preceq g$ on $C_+(Z)$).
  - Lemma 1 (`\label{lem1}`, lines 154--162):
    `OrderCriterion.exists_tendsto_atTop_and_bdd_of_not_functionLE` (repaired statement) and
    `OrderCriterion.not_functionLE_counterexample_zero_one` /
    `OrderCriterion.not_functionLE_counterexample_pos` (counterexamples to the unguarded statement).
  - Corollary 2 (`\label{C}`, lines 164--178):
    `DoubleMetric.exists_unbounded_sequences_of_not_naturalLE` and
    `DoubleMetric.not_naturalLE_one_zeroAt_real`.

## Formalization notes

- Lemma 1 (`\label{lem1}`, lines 154--162) omits a uniform positive lower bound
  $\exists c > 0,\; \forall z \in Z,\; c \le f(z)$ on $f \in C_+(Z)$: without it, $k_n =
  \inf_{Z_n} f(z)$ in line 161 can equal $0$ on a nonempty level set $Z_n$ with $n \ge 1$, making
  $\varphi(n) < k_n$ impossible since every self-homeomorphism $\varphi$ of $[0, \infty)$ satisfies
  $\varphi(n) > \varphi(0) = 0$.
- Corollary 2 (`\label{C}`, line 165) writes "let $c \preceq b$ does not hold" before extracting
  $c(x_n, y_n') \to \infty$ and $\sup_n b(x_n, y_n') < C$ from Lemma 1; because line 150 defines
  $[d] \preceq [b] \iff \exists \varphi,\; b \le \varphi \circ d$ (i.e. $d \preceq b$ in
  $C_+(X \times X)$), Lemma 1 with $f = b$ and $g = c$ corresponds to $\neg ([b] \preceq [c])$ in
  $M(X)$ (`not_naturalLE_one_zeroAt_real` disproves the swapped direction on $X = \mathbb{R}$). See
  `Papers/arxiv_2512_14918/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2512_14918

open Filter Set Topology

namespace OrderCriterion

section FunctionOrder

variable {Z : Type*} [MetricSpace Z]

/-- Dominance preorder $f \preceq g$ on $C_+(Z) = C(Z, [0, \infty))$: there exists a
self-homeomorphism $\varphi$ of $[0, \infty)$ such that $\varphi(g(z)) \le f(z)$ for all
$z \in Z$ (note that the inequality is opposite to the pointwise order). -/
def FunctionLE (f g : C(Z, Set.Ici (0 : ℝ))) : Prop :=
  ∃ φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ), ∀ z : Z, (φ (g z) : ℝ) ≤ (f z : ℝ)

lemma functionLE_def (f g : C(Z, Set.Ici (0 : ℝ))) :
    FunctionLE f g =
      (∃ φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ), ∀ z : Z, (φ (g z) : ℝ) ≤ (f z : ℝ)) := rfl

@[simp, grind =] theorem functionLE_iff (f g : C(Z, Set.Ici (0 : ℝ))) :
    FunctionLE f g ↔
      ∃ φ : Set.Ici (0 : ℝ) ≃ₜ Set.Ici (0 : ℝ), ∀ z : Z, (φ (g z) : ℝ) ≤ (f z : ℝ) := Iff.rfl

/-- Reflexivity of `OrderCriterion.FunctionLE`. -/
@[refl] theorem FunctionLE.refl (f : C(Z, Set.Ici (0 : ℝ))) : FunctionLE f f :=
  ⟨Homeomorph.refl _, fun _ ↦ le_rfl⟩

/-- Transitivity of `OrderCriterion.FunctionLE`. -/
theorem FunctionLE.trans {f g h : C(Z, Set.Ici (0 : ℝ))}
    (hfg : FunctionLE f g) (hgh : FunctionLE g h) : FunctionLE f h := by
  obtain ⟨φ₁, hφ₁⟩ := hfg
  obtain ⟨φ₂, hφ₂⟩ := hgh
  refine ⟨φ₂.trans φ₁, fun z ↦ ?_⟩
  have hsub : φ₂ (h z) ≤ g z := Subtype.coe_le_coe.mp (hφ₂ z)
  have hstep : (φ₁ (φ₂ (h z)) : ℝ) ≤ (φ₁ (g z) : ℝ) :=
    Subtype.coe_le_coe.mpr (HalfLineHomeomorph.monotone_of_iciZero φ₁ hsub)
  exact hstep.trans (hφ₁ z)

end FunctionOrder

section DivergenceCriterion

/-- Constant zero map in `C(ℝ, Set.Ici (0 : ℝ))`. -/
def constZeroRealIci : C(ℝ, Set.Ici (0 : ℝ)) :=
  ⟨fun _ ↦ ⟨0, Set.mem_Ici.mpr le_rfl⟩, continuous_const⟩

/-- Constant one map in `C(ℝ, Set.Ici (0 : ℝ))`. -/
def constOneRealIci : C(ℝ, Set.Ici (0 : ℝ)) :=
  ⟨fun _ ↦ ⟨1, Set.mem_Ici.mpr zero_le_one⟩, continuous_const⟩

/-- Strictly positive map `z ↦ (|z| + 1)⁻¹` in `C(ℝ, Set.Ici (0 : ℝ))` with infimum `0`. -/
noncomputable def invAbsAddOneRealIci : C(ℝ, Set.Ici (0 : ℝ)) where
  toFun z := ⟨(|z| + 1)⁻¹, Set.mem_Ici.mpr (inv_nonneg.mpr (by linarith [abs_nonneg z]))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact Continuous.inv₀ (continuous_abs.add continuous_const) fun z ↦ by linarith [abs_nonneg z]

/-- On $Z = \mathbb{R}$, the functions $f \equiv 0$ (`constZeroRealIci`) and $g \equiv 1$
(`constOneRealIci`) satisfy $\neg (f \preceq g)$, yet no sequence $(z_n)_{n \in \mathbb{N}}$
satisfies $g(z_n) \to \infty$ (showing a uniform positive lower bound on $f$ is necessary for the
divergence criterion). -/
theorem not_functionLE_counterexample_zero_one :
    ¬ FunctionLE constZeroRealIci constOneRealIci ∧
      ¬ ∃ (z : ℕ → ℝ) (C : ℝ), 0 < C ∧
        Tendsto (fun n ↦ (constOneRealIci (z n) : ℝ)) atTop atTop ∧
        sSup (Set.range fun n : ℕ ↦ (constZeroRealIci (z n) : ℝ)) < C := by
  constructor
  · rintro ⟨φ, hφ⟩
    have hle : (φ ⟨1, Set.mem_Ici.mpr zero_le_one⟩ : ℝ) ≤ 0 := hφ 0
    have hpos : (0 : ℝ) < (φ ⟨1, Set.mem_Ici.mpr zero_le_one⟩ : ℝ) := by
      have hlt : (φ ⟨0, Set.mem_Ici.mpr le_rfl⟩ : ℝ) <
          (φ ⟨1, Set.mem_Ici.mpr zero_le_one⟩ : ℝ) :=
        HalfLineHomeomorph.strictMono_coe_of_iciZero φ _ _ zero_lt_one
      rwa [HalfLineHomeomorph.apply_zero_of_iciZero] at hlt
    linarith
  · rintro ⟨z, -, -, htop, -⟩
    obtain ⟨n, hn⟩ := tendsto_atTop_atTop.mp htop 2
    have hval : (constOneRealIci (z n) : ℝ) = 1 := rfl
    linarith [hn n le_rfl]

/-- Even when $f(z) > 0$ for every $z \in Z$, on $Z = \mathbb{R}$ the functions
$f(z) = (\lvert z \rvert + 1)^{-1}$ (`invAbsAddOneRealIci`) and $g \equiv 1$ (`constOneRealIci`)
satisfy $\forall z,\; 0 < f(z)$ and $\neg (f \preceq g)$, yet no sequence satisfies
$g(z_n) \to \infty$. -/
theorem not_functionLE_counterexample_pos :
    (∀ z : ℝ, 0 < (invAbsAddOneRealIci z : ℝ)) ∧
      ¬ FunctionLE invAbsAddOneRealIci constOneRealIci ∧
      ¬ ∃ (z : ℕ → ℝ) (C : ℝ), 0 < C ∧
        Tendsto (fun n ↦ (constOneRealIci (z n) : ℝ)) atTop atTop ∧
        sSup (Set.range fun n : ℕ ↦ (invAbsAddOneRealIci (z n) : ℝ)) < C := by
  refine ⟨fun z ↦ inv_pos.mpr (by linarith [abs_nonneg z]), ?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    set r : ℝ := (φ ⟨1, Set.mem_Ici.mpr zero_le_one⟩ : ℝ)
    have hr : 0 < r := by
      have hlt : (φ ⟨0, Set.mem_Ici.mpr le_rfl⟩ : ℝ) < r :=
        HalfLineHomeomorph.strictMono_coe_of_iciZero φ _ _ zero_lt_one
      rwa [HalfLineHomeomorph.apply_zero_of_iciZero] at hlt
    obtain ⟨n, hn⟩ := exists_nat_gt r⁻¹
    have hle : r ≤ (|(n : ℝ)| + 1)⁻¹ := hφ (n : ℝ)
    have hden_pos : 0 < |(n : ℝ)| + 1 := by linarith [abs_nonneg (n : ℝ)]
    have hn_le : |(n : ℝ)| + 1 ≤ r⁻¹ := (le_inv_comm₀ hr hden_pos).mp hle
    rw [abs_of_nonneg (Nat.cast_nonneg n)] at hn_le
    linarith
  · rintro ⟨z, -, -, htop, -⟩
    obtain ⟨n, hn⟩ := tendsto_atTop_atTop.mp htop 2
    have hval : (constOneRealIci (z n) : ℝ) = 1 := rfl
    linarith [hn n le_rfl]

/-- Divergence criterion for `OrderCriterion.FunctionLE`: let $Z$ be a metric space and
$f, g \in C_+(Z)$, and assume there exists $c > 0$ such that $c \le f(z)$ for all $z \in Z$.
If $f \preceq g$ does not hold, then there exist a sequence $(z_n)_{n \in \mathbb{N}}$ in $Z$ and
$C > 0$ such that $\lim_{n \to \infty} g(z_n) = \infty$, the range of $f(z_n)$ is bounded above,
and $\sup_{n \in \mathbb{N}} f(z_n) < C$. -/
theorem exists_tendsto_atTop_and_bdd_of_not_functionLE {Z : Type*} [MetricSpace Z]
    {f g : C(Z, Set.Ici (0 : ℝ))} (hf_gap : ∃ c : ℝ, 0 < c ∧ ∀ z : Z, c ≤ (f z : ℝ))
    (hnot : ¬ FunctionLE f g) :
    ∃ (z : ℕ → Z) (C : ℝ), 0 < C ∧
      Tendsto (fun n ↦ (g (z n) : ℝ)) atTop atTop ∧
      BddAbove (Set.range fun n : ℕ ↦ (f (z n) : ℝ)) ∧
      sSup (Set.range fun n : ℕ ↦ (f (z n) : ℝ)) < C := by
  classical
  by_contra hno
  apply hnot
  obtain ⟨c, hc, hfgap⟩ := hf_gap
  have hcontra : ∀ z : ℕ → Z, Tendsto (fun n ↦ (g (z n) : ℝ)) atTop atTop →
      Tendsto (fun n ↦ (f (z n) : ℝ)) atTop atTop := by
    intro z hgz
    by_contra hfz
    rw [tendsto_atTop_atTop] at hfz
    push Not at hfz
    obtain ⟨B, hB⟩ := hfz
    let k : ℕ → ℕ := fun n ↦
      Nat.recOn n (Classical.choose (hB 0)) fun _ prev ↦
        Classical.choose (hB (prev + 1))
    have hk_spec : ∀ n : ℕ, (f (z (k n)) : ℝ) < B := by
      intro n
      cases n with
      | zero => exact (Classical.choose_spec (hB 0)).2
      | succ m => exact (Classical.choose_spec (hB (k m + 1))).2
    have hk_mono : StrictMono k := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_of_succ_le (Classical.choose_spec (hB (k m + 1))).1
    let C : ℝ := max B 0 + 2
    have hC_pos : 0 < C := by positivity
    have hsub_top : Tendsto (fun n ↦ (g (z (k n)) : ℝ)) atTop atTop :=
      hgz.comp hk_mono.tendsto_atTop
    have hbdd : BddAbove (Set.range fun n : ℕ ↦ (f (z (k n)) : ℝ)) :=
      ⟨max B 0 + 1, by
        rintro _ ⟨n, rfl⟩
        exact (hk_spec n).le.trans (by linarith [le_max_left B 0])⟩
    have hsup_le : sSup (Set.range fun n : ℕ ↦ (f (z (k n)) : ℝ)) ≤ max B 0 + 1 :=
      csSup_le (Set.range_nonempty _) fun _ ⟨n, hneq⟩ ↦
        hneq ▸ (hk_spec n).le.trans (by linarith [le_max_left B 0])
    exact hno ⟨fun n ↦ z (k n), C, hC_pos, hsub_top, hbdd,
      lt_of_le_of_lt hsup_le (by dsimp only [C]; linarith)⟩
  let S : ℕ → Set Z := fun n ↦ {z : Z | (n : ℝ) ≤ (g z : ℝ) ∧ (g z : ℝ) ≤ (n : ℝ) + 1}
  let b : ℕ → ℝ := fun n ↦
    if (S n).Nonempty then sInf ((fun z : Z ↦ (f z : ℝ)) '' S n) else c + (n : ℝ)
  have hb_pos : ∀ n : ℕ, 0 < b n := by
    intro n
    dsimp only [b]
    split_ifs with hSn
    · have hle : c ≤ sInf ((fun z : Z ↦ (f z : ℝ)) '' S n) :=
        le_csInf (hSn.image _) (by rintro _ ⟨z, -, rfl⟩; exact hfgap z)
      exact hc.trans_le hle
    · positivity
  have hb_top : Tendsto b atTop atTop := by
    by_contra hb_not
    rw [tendsto_atTop_atTop] at hb_not
    push Not at hb_not
    obtain ⟨D, hD⟩ := hb_not
    let M₀ : ℕ := Nat.ceil (max D 0) + 1
    let mSeq : ℕ → ℕ := fun i ↦
      Nat.recOn i (Classical.choose (hD M₀)) fun _ prev ↦
        Classical.choose (hD (max (prev + 1) M₀))
    have hm_mono : StrictMono mSeq := strictMono_nat_of_lt_succ fun j ↦
      Nat.lt_of_succ_le
        ((le_max_left _ _).trans (Classical.choose_spec (hD (max (mSeq j + 1) M₀))).1)
    have hm_gt : ∀ i : ℕ, max D 0 < Nat.cast (R := ℝ) (mSeq i) := by
      intro i
      have hceil : M₀ ≤ mSeq i := by
        cases i with
        | zero => exact (Classical.choose_spec (hD M₀)).1
        | succ j =>
          exact (le_max_right _ _).trans (Classical.choose_spec (hD (max (mSeq j + 1) M₀))).1
      have hle1 : max D 0 ≤ (Nat.ceil (max D 0) : ℝ) := Nat.le_ceil (max D 0)
      have hle2 : (Nat.ceil (max D 0) : ℝ) + 1 ≤ Nat.cast (R := ℝ) (mSeq i) := by
        dsimp only [M₀] at hceil
        exact_mod_cast hceil
      linarith
    have hm_lt : ∀ i : ℕ, b (mSeq i) < D := by
      intro i
      cases i with
      | zero => exact (Classical.choose_spec (hD M₀)).2
      | succ j => exact (Classical.choose_spec (hD (max (mSeq j + 1) M₀))).2
    have hSn_ne : ∀ i : ℕ, (S (mSeq i)).Nonempty := by
      intro i
      by_contra hempty
      have hbi : b (mSeq i) = c + Nat.cast (R := ℝ) (mSeq i) := by
        dsimp only [b]
        split_ifs
        rfl
      have hlt := hm_lt i
      rw [hbi] at hlt
      linarith [hm_gt i, le_max_left D 0, hc]
    have hex_z : ∀ i : ℕ, ∃ z ∈ S (mSeq i), (f z : ℝ) < max D 0 + 1 := by
      intro i
      have hlt : sInf ((fun z : Z ↦ (f z : ℝ)) '' S (mSeq i)) < max D 0 + 1 := by
        have hbi : b (mSeq i) = sInf ((fun z : Z ↦ (f z : ℝ)) '' S (mSeq i)) := by
          have : (S (mSeq i)).Nonempty := hSn_ne i
          dsimp only [b]
          split_ifs
          rfl
        have hlt0 := hm_lt i
        rw [hbi] at hlt0
        linarith [le_max_left D 0]
      obtain ⟨_, ⟨z, hzS, rfl⟩, hfz⟩ := (csInf_lt_iff ⟨0, by
        rintro _ ⟨w, -, rfl⟩; exact Set.mem_Ici.mp (f w).2⟩ ((hSn_ne i).image _)).mp hlt
      exact ⟨z, hzS, hfz⟩
    choose zSeq hzS hfz_lt using hex_z
    have hg_top : Tendsto (fun i ↦ (g (zSeq i) : ℝ)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro L
      refine ⟨Nat.ceil L, fun i hi ↦ ?_⟩
      have h1 : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
      have h2 : (Nat.ceil L : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
      have h3 : (i : ℝ) ≤ Nat.cast (R := ℝ) (mSeq i) := by exact_mod_cast hm_mono.id_le i
      exact (h1.trans (h2.trans h3)).trans (hzS i).1
    have hf_top := hcontra zSeq hg_top
    obtain ⟨i, hi⟩ := tendsto_atTop_atTop.mp hf_top (max D 0 + 1)
    linarith [hi i le_rfl, hfz_lt i]
  obtain ⟨φ, hφ⟩ := HalfLineHomeomorph.exists_iciZero_nat_succ_lt hb_pos hb_top
  refine ⟨φ, fun z ↦ ?_⟩
  set n := Nat.floor (g z : ℝ)
  have hgz_nonneg : 0 ≤ (g z : ℝ) := Set.mem_Ici.mp (g z).2
  have hn_le : (n : ℝ) ≤ (g z : ℝ) := Nat.floor_le hgz_nonneg
  have hlt_succ : (g z : ℝ) < (n : ℝ) + 1 := Nat.lt_floor_add_one (g z : ℝ)
  have hzS : z ∈ S n := ⟨hn_le, hlt_succ.le⟩
  have : (S n).Nonempty := ⟨z, hzS⟩
  have hbn_eq : b n = sInf ((fun w : Z ↦ (f w : ℝ)) '' S n) := by
    dsimp only [b]
    split_ifs
    rfl
  have hphi_le : (φ (g z) : ℝ) ≤
      (φ ⟨(n : ℝ) + 1, Set.mem_Ici.mpr (by positivity)⟩ : ℝ) :=
    HalfLineHomeomorph.monotone_coe_of_iciZero φ (g z).2 _ hlt_succ.le
  have hbn_le_fz : b n ≤ (f z : ℝ) := by
    rw [hbn_eq]
    exact csInf_le ⟨0, by rintro _ ⟨w, -, rfl⟩; exact Set.mem_Ici.mp (f w).2⟩ ⟨z, hzS, rfl⟩
  exact (hphi_le.trans (hφ n).le).trans hbn_le_fz

end DivergenceCriterion

end OrderCriterion

namespace DoubleMetric

section UnboundedSequences

variable {X : Type*} [MetricSpace X]

/-- Cross-copy distance of `d : DoubleMetric X` bundled as a continuous `[0, ∞)`-valued map on
`X × X`. -/
def crossContinuousMap (d : DoubleMetric X) : C(X × X, Set.Ici (0 : ℝ)) where
  toFun p := ⟨d.cross p.1 p.2, d.cross_mem_ici p.1 p.2⟩
  continuous_toFun := d.continuous_cross.subtype_mk _

@[simp] lemma apply_crossContinuousMap (d : DoubleMetric X) (x y : X) :
    d.crossContinuousMap (x, y) = ⟨d.cross x y, d.cross_mem_ici x y⟩ := rfl

@[simp, grind =] lemma coe_crossContinuousMap (d : DoubleMetric X) (p : X × X) :
    (d.crossContinuousMap p : ℝ) = d.cross p.1 p.2 := rfl

/-- Geometric order on `DoubleMetricQuotient X` coincides with `OrderCriterion.FunctionLE` on
`X × X` (with the same argument order: `[b] ⪯ [c] ↔ b ⪯ c` in $C_+(X \times X)$). -/
theorem naturalLE_iff_functionLE {b c : DoubleMetric X} :
    InverseSemigroup.NaturalLE (DoubleMetricQuotient.mk b) (DoubleMetricQuotient.mk c) ↔
      OrderCriterion.FunctionLE b.crossContinuousMap c.crossContinuousMap := by
  rw [DoubleMetricQuotient.naturalLE_iff, OrderCriterion.functionLE_iff]
  constructor
  · rintro ⟨φ, hφ⟩
    refine ⟨φ.symm, fun ⟨x, y⟩ ↦ ?_⟩
    rw [apply_crossContinuousMap, coe_crossContinuousMap]
    exact (HalfLineHomeomorph.coe_iciZero_symm_le_iff φ
      (hx := c.cross_mem_ici x y) (hy := b.cross_mem_ici x y)).mpr (hφ x y)
  · rintro ⟨ψ, hψ⟩
    refine ⟨ψ.symm, fun x y ↦ ?_⟩
    have h0 := hψ (x, y)
    rw [apply_crossContinuousMap, coe_crossContinuousMap] at h0
    exact (HalfLineHomeomorph.coe_iciZero_le_symm_iff ψ
      (hx := c.cross_mem_ici x y) (hy := b.cross_mem_ici x y)).mpr h0

/-- Unbounded sequence extraction from failure of natural partial order: let
$b, c \in \mathcal{M}(X)$ be metrics on the double of a metric space $X$ such that
$[b] \preceq [c]$ does not hold in $M(X)$ (equivalently, $b \preceq c$ does not hold in
$C_+(X \times X)$). Then there exist unbounded sequences $(x_n)_{n \in \mathbb{N}}$ and
$(y_n)_{n \in \mathbb{N}}$ in $X$ and $C > 0$ such that $\lim_{n \to \infty} c(x_n, y_n') = \infty$,
the range of $b(x_n, y_n')$ is bounded above, and $\sup_{n \in \mathbb{N}} b(x_n, y_n') < C$. -/
theorem exists_unbounded_sequences_of_not_naturalLE {b c : DoubleMetric X}
    (hnot : ¬ InverseSemigroup.NaturalLE (DoubleMetricQuotient.mk b) (DoubleMetricQuotient.mk c)) :
    ∃ (x y : ℕ → X) (C : ℝ), 0 < C ∧
      ¬ Bornology.IsBounded (Set.range x) ∧
      ¬ Bornology.IsBounded (Set.range y) ∧
      Tendsto (fun n ↦ c.cross (x n) (y n)) atTop atTop ∧
      BddAbove (Set.range fun n : ℕ ↦ b.cross (x n) (y n)) ∧
      sSup (Set.range fun n : ℕ ↦ b.cross (x n) (y n)) < C := by
  have hnot_fn : ¬ OrderCriterion.FunctionLE b.crossContinuousMap c.crossContinuousMap :=
    fun hfn ↦ hnot (naturalLE_iff_functionLE.mpr hfn)
  obtain ⟨c₀, hc₀, hbgap⟩ := b.pos_gap_cross
  have hgap_fn : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ p : X × X, c₀ ≤ (b.crossContinuousMap p : ℝ) :=
    ⟨c₀, hc₀, fun p ↦ hbgap p.1 p.2⟩
  obtain ⟨z, C, hC, hctop, hbbdd, hbsup⟩ :=
    OrderCriterion.exists_tendsto_atTop_and_bdd_of_not_functionLE hgap_fn hnot_fn
  let x : ℕ → X := fun n ↦ (z n).1
  let y : ℕ → X := fun n ↦ (z n).2
  have hctop' : Tendsto (fun n ↦ c.cross (x n) (y n)) atTop atTop := hctop
  have hbbdd' : BddAbove (Set.range fun n : ℕ ↦ b.cross (x n) (y n)) := hbbdd
  have hbsup' : sSup (Set.range fun n : ℕ ↦ b.cross (x n) (y n)) < C := hbsup
  have hb_lt : ∀ n : ℕ, b.cross (x n) (y n) < C := fun n ↦
    (le_csSup hbbdd' ⟨n, rfl⟩).trans_lt hbsup'
  have hx_unbdd : ¬ Bornology.IsBounded (Set.range x) := by
    intro hxbdd
    rw [Metric.isBounded_iff_subset_closedBall (x 0)] at hxbdd
    obtain ⟨Rx, hRx⟩ := hxbdd
    have hx_le : ∀ n : ℕ, dist (x n) (x 0) ≤ Rx := fun n ↦
      Metric.mem_closedBall.mp (hRx ⟨n, rfl⟩)
    have hy_le : ∀ n : ℕ, dist (y n) (x 0) ≤ b.cross (x 0) (x 0) + Rx + C := by
      intro n
      have h1 : dist (y n) (x 0) ≤ b.cross (x n) (y n) + b.cross (x n) (x 0) :=
        b.dist_le_cross_add_cross_left (x n) (y n) (x 0)
      have h2 : b.cross (x n) (x 0) ≤ dist (x n) (x 0) + b.cross (x 0) (x 0) :=
        b.cross_le_dist_add_cross (x n) (x 0) (x 0)
      linarith [hb_lt n, hx_le n]
    have hc_le : ∀ n : ℕ,
        c.cross (x n) (y n) ≤ Rx + c.cross (x 0) (x 0) + (b.cross (x 0) (x 0) + Rx + C) := by
      intro n
      have h1 : c.cross (x n) (y n) ≤ dist (x n) (x 0) + c.cross (x 0) (y n) :=
        c.cross_le_dist_add_cross (x n) (x 0) (y n)
      have h2 : c.cross (x 0) (y n) ≤ c.cross (x 0) (x 0) + dist (x 0) (y n) :=
        c.cross_le_cross_add_dist (x 0) (y n) (x 0)
      rw [dist_comm (x 0) (y n)] at h2
      linarith [hx_le n, hy_le n]
    obtain ⟨n, hn⟩ := tendsto_atTop_atTop.mp hctop'
      (Rx + c.cross (x 0) (x 0) + (b.cross (x 0) (x 0) + Rx + C) + 1)
    linarith [hn n le_rfl, hc_le n]
  have hy_unbdd : ¬ Bornology.IsBounded (Set.range y) := by
    intro hybdd
    rw [Metric.isBounded_iff_subset_closedBall (x 0)] at hybdd
    obtain ⟨Ry, hRy⟩ := hybdd
    have hy_le : ∀ n : ℕ, dist (y n) (x 0) ≤ Ry := fun n ↦
      Metric.mem_closedBall.mp (hRy ⟨n, rfl⟩)
    refine hx_unbdd
      (Metric.isBounded_iff_subset_closedBall (x 0) |>.mpr ⟨Ry + b.cross (x 0) (x 0) + C, ?_⟩)
    rintro _ ⟨n, rfl⟩
    rw [Metric.mem_closedBall]
    have h1 : dist (x n) (x 0) ≤ b.cross (x n) (y n) + b.cross (x 0) (y n) :=
      b.dist_le_cross_add_cross_right (x n) (x 0) (y n)
    have h2 : b.cross (x 0) (y n) ≤ b.cross (x 0) (x 0) + dist (x 0) (y n) :=
      b.cross_le_cross_add_dist (x 0) (y n) (x 0)
    rw [dist_comm (x 0) (y n)] at h2
    linarith [hb_lt n, hy_le n]
  exact ⟨x, y, C, hC, hx_unbdd, hy_unbdd, hctop', hbbdd', hbsup'⟩

/-- Counterexample showing the swapped order direction fails on $X = \mathbb{R}$: for
$b = d_0(x, y') = \lvert x \rvert + 1 + \lvert y \rvert$ (`zeroAt 0`, representing
$0 \in M(\mathbb{R})$) and $c = d_1(x, y') = \lvert x - y \rvert + 1$ (`one ℝ`, representing
$1 \in M(\mathbb{R})$), $\neg ([c] \preceq [b])$ holds in $M(\mathbb{R})$, yet
$c(x, y') \le b(x, y')$ everywhere on $\mathbb{R} \times \mathbb{R}$, so no sequence $(x_n, y_n)$
can satisfy $c(x_n, y_n') \to \infty$ with $b(x_n, y_n')$ bounded. -/
theorem not_naturalLE_one_zeroAt_real :
    ¬ InverseSemigroup.NaturalLE
        (DoubleMetricQuotient.mk (one ℝ))
        (DoubleMetricQuotient.mk (zeroAt (0 : ℝ))) ∧
      ¬ ∃ (x y : ℕ → ℝ) (C : ℝ), 0 < C ∧
        Tendsto (fun n ↦ (one ℝ).cross (x n) (y n)) atTop atTop ∧
        BddAbove (Set.range fun n : ℕ ↦ (zeroAt (0 : ℝ)).cross (x n) (y n)) ∧
        sSup (Set.range fun n : ℕ ↦ (zeroAt (0 : ℝ)).cross (x n) (y n)) < C := by
  constructor
  · intro hle
    rw [DoubleMetricQuotient.naturalLE_iff] at hle
    obtain ⟨φ, hφ⟩ := hle
    obtain ⟨n, hn⟩ := exists_nat_gt ((φ ⟨1, Set.mem_Ici.mpr zero_le_one⟩ : ℝ) / 2)
    have h0 := hφ (n : ℝ) (n : ℝ)
    have hone : (one ℝ).cross (n : ℝ) (n : ℝ) = 1 := by
      rw [cross_one, dist_self, zero_add]
    have hzero : (zeroAt (0 : ℝ)).cross (n : ℝ) (n : ℝ) = 2 * (n : ℝ) + 1 := by
      rw [cross_zeroAt, Real.dist_eq, Real.dist_eq, sub_zero, zero_sub, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg n)]
      ring
    have hphi1 : (φ ⟨(one ℝ).cross (n : ℝ) (n : ℝ), (one ℝ).cross_mem_ici _ _⟩ : ℝ) =
        (φ ⟨1, Set.mem_Ici.mpr zero_le_one⟩ : ℝ) :=
      congrArg (fun t : Set.Ici (0 : ℝ) ↦ (φ t : ℝ)) (Subtype.ext hone)
    linarith
  · rintro ⟨x, y, C, -, hctop, hbbdd, hbsup⟩
    obtain ⟨n, hn⟩ := tendsto_atTop_atTop.mp hctop (C + 1)
    have hbn : (zeroAt (0 : ℝ)).cross (x n) (y n) < C :=
      (le_csSup hbbdd ⟨n, rfl⟩).trans_lt hbsup
    have hcn_ge : C + 1 ≤ (one ℝ).cross (x n) (y n) := hn n le_rfl
    have hle : (one ℝ).cross (x n) (y n) ≤ (zeroAt (0 : ℝ)).cross (x n) (y n) := by
      rw [cross_one, cross_zeroAt, Real.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, zero_sub,
        abs_neg]
      linarith [abs_sub (x n) (y n)]
    linarith

end UnboundedSequences

end DoubleMetric

end Papers.arxiv_2512_14918
