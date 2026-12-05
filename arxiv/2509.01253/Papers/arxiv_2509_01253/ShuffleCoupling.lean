module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Biswas, Philippe Chartier, Akash
   Dhasade, Tom Jurien, David Kerriou, Anne-Marie Kerrmarec, Mohammed Lemou, Franklin Tranie,
   Martijn de Vos, Milos Vujasinovic, "Practical and Private Hybrid ML Inference with Fully
   Homomorphic Encryption", arXiv:2509.01253, https://arxiv.org/abs/2509.01253. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.HockeyStick

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shuffling, Independent Tuple Products, and Approximate-to-Pure LDP Coupling (`arXiv:2509.01253`)

This module develops the discrete-probability and hockey-stick divergence infrastructure for
Theorem 2 (`th:DP_amp_gen`, Section 5, `main.tex:489-497`) of Biswas et al., *"Practical and
Private Hybrid ML Inference with Fully Homomorphic Encryption"* (`arXiv:2509.01253`), working
over completely general input and output types `X : Type u`, `Y : Type v` (without finiteness
restrictions):

1. **Independent tuple products and shuffling**: `indepTuple`, `shufflePMF`, `shuffleMechanism`,
   coordinate-permutation invariance (`shufflePMF_indepTuple_comp_perm`), and total-variation
   subadditivity (`hockeyStick_one_indepTuple_le`).
2. **Two-point mixtures and amplification**: `mixPMF` and the exact hockey-stick contraction
   `hockeyStick_mixPMF_le` yielding the `(exp ε₀ - 1) / (exp ε₀ + 1)` amplification factor.
3. **Approximate-to-pure LDP coupling**:
   - `exists_pure_pair_of_hockeyStick_le`: midpoint-preserving `(ε₀, 0)`-indistinguishable
     approximation of an `(ε₀, δ₀)`-close pair `(μ₀, μ₁)` within TV distance
     `δ₀ / (exp ε₀ + 1)`.
   - `exists_lower_bounded_of_hockeyStick_le`: lower-bounded approximation of `μ` exceeding
     `exp (-ε₀) / 2 · (μ₀ + μ₁)` within TV distance `exp (-ε₀) · δ₀`.

All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2509_01253

open scoped ENNReal
open Cslib.Probability.PMF

/-! ### Independent tuple products over arbitrary output types -/

section IndepTuple

variable {Y : Type*}

/-- Independent product of `n` distributions `p : Fin n → PMF Y` over an arbitrary output type
`Y`, built by recursion without requiring `Finite Y`. -/
noncomputable def indepTuple : ∀ {n : ℕ}, (Fin n → PMF Y) → PMF (Fin n → Y)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, p => (p 0).bind fun y₀ => (indepTuple (fun i => p i.succ)).map (Fin.cons y₀)

/-- Pointwise mass formula for `indepTuple`: `indepTuple p y = ∏ i, p i (y i)`. -/
theorem indepTuple_apply {n : ℕ} (p : Fin n → PMF Y) (y : Fin n → Y) :
    indepTuple p y = ∏ i, p i (y i) := by
  classical
  induction n with
  | zero =>
    have hy : y = Fin.elim0 := funext fun i => i.elim0
    subst hy
    simp [indepTuple]
  | succ n ih =>
    rw [indepTuple, PMF.bind_apply, Fin.prod_univ_succ]
    have hmap (y₀ : Y) :
        ((indepTuple (fun i : Fin n => p i.succ)).map (Fin.cons y₀)) y =
        if y₀ = y 0 then ∏ i : Fin n, p i.succ (y i.succ) else 0 := by
      rw [PMF.map_apply]
      split_ifs with h0
      · subst h0
        rw [tsum_eq_single (Fin.tail y)]
        · simp [Fin.cons_self_tail, ih, Fin.tail]
        · intro z hz
          have hne : y ≠ Fin.cons (y 0) z := by
            intro heq
            apply hz
            funext i
            have := congrFun heq i.succ
            simpa [Fin.tail] using this.symm
          simp [hne]
      · refine tsum_eq_zero_iff.mpr fun z => ?_
        have hne : y ≠ Fin.cons y₀ z := by
          intro heq
          have := congrFun heq 0
          exact h0 (by simpa using this.symm)
        simp [hne]
    simp_rw [hmap]
    rw [tsum_eq_single (y 0)]
    · simp
    · intro y₀ hy₀
      simp [hy₀]

/-- `indepTuple` on `Fin.cons p₀ rest`. -/
theorem indepTuple_cons {n : ℕ} (p₀ : PMF Y) (rest : Fin n → PMF Y) :
    indepTuple (Fin.cons p₀ rest) = p₀.bind fun y₀ => (indepTuple rest).map (Fin.cons y₀) := by
  ext y
  rw [indepTuple, PMF.bind_apply, PMF.bind_apply]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- Linearity of `indepTuple` in coordinate `0` under `PMF.bind`. -/
theorem indepTuple_cons_bind {n : ℕ} {α : Type*} (q : PMF α) (K : α → PMF Y)
    (rest : Fin n → PMF Y) :
    indepTuple (Fin.cons (q.bind K) rest) =
      q.bind fun a => indepTuple (Fin.cons (K a) rest) := by
  simp only [indepTuple_cons, PMF.bind_bind]

/-- Coordinate-permutation equivariance of `indepTuple`. -/
theorem indepTuple_map_perm {n : ℕ} (p : Fin n → PMF Y) (σ : Equiv.Perm (Fin n)) :
    (indepTuple p).map (fun y => y ∘ σ) = indepTuple (p ∘ σ) := by
  classical
  ext z
  rw [PMF.map_apply, indepTuple_apply]
  rw [tsum_eq_single (z ∘ σ.symm)]
  · have hcomp : z = (z ∘ σ.symm) ∘ σ := by
      funext i; simp
    split_ifs
    rw [indepTuple_apply]
    refine Fintype.prod_equiv σ.symm _ _ fun i => ?_
    simp
  · intro y hy
    have hne : z ≠ y ∘ σ := by
      intro heq
      apply hy
      funext i
      have := congrFun heq (σ.symm i)
      simpa using this.symm
    simp [hne]

/-- Convexity of hockey-stick divergence in the second argument of `PMF.bind`. -/
theorem hockeyStick_bind_right_le {α β : Type*} (c : ℝ≥0∞) (r : PMF α) (K₁ K₂ : α → PMF β) :
    hockeyStick c (r.bind K₁) (r.bind K₂) ≤ ∑' a, r a * hockeyStick c (K₁ a) (K₂ a) := by
  have hpt (b : β) :
      (r.bind K₁) b - c * (r.bind K₂) b ≤ ∑' a, r a * (K₁ a b - c * K₂ a b) := by
    rw [PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left, tsub_le_iff_left, ← tsum_add]
    refine tsum_le_tsum fun a => ?_
    calc r a * K₁ a b ≤ r a * (c * K₂ a b + (K₁ a b - c * K₂ a b)) := by
          gcongr; exact le_add_tsub
      _ = c * (r a * K₂ a b) + r a * (K₁ a b - c * K₂ a b) := by ring
  calc hockeyStick c (r.bind K₁) (r.bind K₂)
      ≤ ∑' b, ∑' a, r a * (K₁ a b - c * K₂ a b) := tsum_le_tsum hpt
    _ = ∑' a, ∑' b, r a * (K₁ a b - c * K₂ a b) := tsum_comm
    _ = ∑' a, r a * hockeyStick c (K₁ a) (K₂ a) :=
      tsum_congr fun a => by rw [ENNReal.tsum_mul_left, hockeyStick]

/-- **Product TV subadditivity**: the total variation distance (`hockeyStick 1`) between two
independent tuple products is bounded by the sum of the coordinatewise TV distances. -/
theorem hockeyStick_one_indepTuple_le {n : ℕ} (p q : Fin n → PMF Y) :
    hockeyStick 1 (indepTuple p) (indepTuple q) ≤ ∑ i, hockeyStick 1 (p i) (q i) := by
  induction n with
  | zero =>
    rw [indepTuple, indepTuple, hockeyStick_self le_rfl]
    simp
  | succ n ih =>
    rw [indepTuple, indepTuple, Fin.sum_univ_succ]
    set P' : PMF (Fin n → Y) := indepTuple (fun i : Fin n => p i.succ)
    set Q' : PMF (Fin n → Y) := indepTuple (fun i : Fin n => q i.succ)
    let f : Y → (Fin n → Y) → (Fin (n + 1) → Y) := fun y₀ => Fin.cons (α := fun _ => Y) y₀
    let K1 : Y → PMF (Fin (n + 1) → Y) := fun y₀ => P'.map (f y₀)
    let K2 : Y → PMF (Fin (n + 1) → Y) := fun y₀ => Q'.map (f y₀)
    have htri := hockeyStick_mul_le 1 1 ((p 0).bind K1) ((q 0).bind K1) ((q 0).bind K2)
    rw [one_mul, one_mul] at htri
    refine htri.trans (add_le_add (hockeyStick_bind_le 1 (p 0) (q 0) K1) ?_)
    have hstep1 : hockeyStick 1 ((q 0).bind K1) ((q 0).bind K2) ≤
        ∑' y₀, q 0 y₀ * hockeyStick 1 (K1 y₀) (K2 y₀) :=
      hockeyStick_bind_right_le 1 (q 0) K1 K2
    have hstep2 : (∑' y₀, q 0 y₀ * hockeyStick 1 (K1 y₀) (K2 y₀)) ≤
        ∑' y₀, q 0 y₀ * hockeyStick 1 P' Q' :=
      tsum_le_tsum fun y₀ =>
        mul_le_mul_of_nonneg_left (hockeyStick_map_le 1 P' Q' (f y₀)) zero_le
    have hstep3 : (∑' y₀, q 0 y₀ * hockeyStick 1 P' Q') = hockeyStick 1 P' Q' := by
      rw [ENNReal.tsum_mul_right, (q 0).tsum_coe, one_mul]
    exact (hstep1.trans hstep2).trans (hstep3.le.trans (ih (fun i => p i.succ) (fun i => q i.succ)))

/-! ### Uniform shuffling and the shuffled local-DP mechanism -/

/-- Uniform random shuffler `ψ : PMF (Fin n → Y) → PMF (Fin n → Y)` applying a uniformly random
permutation `σ ∈ S_n` to the coordinates of a tuple (Section 5, `main.tex:490`). -/
noncomputable def shufflePMF {n : ℕ} (μ : PMF (Fin n → Y)) : PMF (Fin n → Y) :=
  μ.bind fun y =>
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).map
      (fun (σ : Equiv.Perm (Fin n)) (i : Fin n) => y (σ i))

/-- The shuffled local-randomizer mechanism `ψ ∘ R^n` on `n`-element tuples
(Section 5, `main.tex:490-496`). -/
noncomputable def shuffleMechanism {X : Type*} (n : ℕ) (R : X → PMF Y) (x : Fin n → X) :
    PMF (Fin n → Y) :=
  shufflePMF (indepTuple (fun i => R (x i)))

/-- `shufflePMF` commutes with `PMF.bind`. -/
theorem shufflePMF_bind {α : Type*} {n : ℕ} (μ : PMF α) (K : α → PMF (Fin n → Y)) :
    shufflePMF (μ.bind K) = μ.bind fun a => shufflePMF (K a) := by
  simp only [shufflePMF, PMF.bind_bind]

/-- Data-processing inequality for `shufflePMF`: random shuffling never increases hockey-stick
divergence. -/
theorem hockeyStick_shufflePMF_le {n : ℕ} (c : ℝ≥0∞) (μ ν : PMF (Fin n → Y)) :
    hockeyStick c (shufflePMF μ) (shufflePMF ν) ≤ hockeyStick c μ ν :=
  hockeyStick_bind_le c μ ν _

/-- Uniform distribution on `Equiv.Perm (Fin n)` is invariant under left multiplication by any
permutation `τ`. -/
private lemma uniformPerm_map_mul_left {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n))).map (fun σ => τ * σ) =
      Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin n)) :=
  Cslib.Probability.PMF.uniformOfFintype_map_equiv (Equiv.mulLeft τ)

/-- **Permutation invariance of `shufflePMF` on independent products**: permuting the coordinate
distributions does not change the shuffled output distribution. -/
theorem shufflePMF_indepTuple_comp_perm {n : ℕ} (p : Fin n → PMF Y) (τ : Equiv.Perm (Fin n)) :
    shufflePMF (indepTuple (p ∘ τ)) = shufflePMF (indepTuple p) := by
  rw [← indepTuple_map_perm p τ, shufflePMF, shufflePMF, PMF.bind_map]
  congr 1
  funext y
  have hcomp : (fun (σ : Equiv.Perm (Fin n)) (i : Fin n) => y (τ (σ i))) =
      (fun (π : Equiv.Perm (Fin n)) (i : Fin n) => y (π i)) ∘ (fun σ => τ * σ) := by
    funext σ i
    simp
  dsimp only [Function.comp_def]
  rw [hcomp, ← PMF.map_comp, uniformPerm_map_mul_left]

/-- **Permutation invariance of `shuffleMechanism`**: permuting the input tuple `x` by any
`τ ∈ S_n` yields the same shuffled output distribution `shufflePMF (indepTuple (R ∘ x ∘ τ))`. -/
theorem shuffleMechanism_eq_shufflePMF_comp_perm {X : Type*} {n : ℕ} (R : X → PMF Y)
    (x : Fin n → X) (τ : Equiv.Perm (Fin n)) :
    shuffleMechanism n R x = shufflePMF (indepTuple (fun i => R (x (τ i)))) := by
  unfold shuffleMechanism
  exact (shufflePMF_indepTuple_comp_perm (fun i => R (x i)) τ).symm

/-- Linearity of `shufflePMF ∘ indepTuple` in coordinate `0`. -/
theorem shufflePMF_indepTuple_cons_bind {n : ℕ} {α : Type*} (q : PMF α) (K : α → PMF Y)
    (rest : Fin n → PMF Y) :
    shufflePMF (indepTuple (Fin.cons (q.bind K) rest)) =
      q.bind fun a => shufflePMF (indepTuple (Fin.cons (K a) rest)) := by
  rw [indepTuple_cons_bind, shufflePMF_bind]

end IndepTuple

/-! ### Two-point mixtures and exact hockey-stick amplification -/

section Mixtures

variable {α : Type*}

/-- Convex mixture `q · P₀ + (1 - q) · P₁` of two discrete distributions for `q ∈ [0, 1]`. -/
noncomputable def mixPMF (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (P₀ P₁ : PMF α) : PMF α :=
  ⟨fun a => ENNReal.ofReal q * P₀ a + ENNReal.ofReal (1 - q) * P₁ a, by
    have hsum : ∑' a, (ENNReal.ofReal q * P₀ a + ENNReal.ofReal (1 - q) * P₁ a) = 1 := by
      rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, P₀.tsum_coe, P₁.tsum_coe,
        mul_one, mul_one, ← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel,
        ENNReal.ofReal_one]
    exact hsum ▸ CompleteLattice.summable.hasSum⟩

@[simp]
theorem mixPMF_apply (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (P₀ P₁ : PMF α) (a : α) :
    mixPMF q hq0 hq1 P₀ P₁ a = ENNReal.ofReal q * P₀ a + ENNReal.ofReal (1 - q) * P₁ a := by
  unfold mixPMF; rfl

/-- Binding a Markov kernel distributes over `mixPMF`. -/
theorem mixPMF_bind {β : Type*} (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P₀ P₁ : PMF α) (K : α → PMF β) :
    (mixPMF q hq0 hq1 P₀ P₁).bind K = mixPMF q hq0 hq1 (P₀.bind K) (P₁.bind K) := by
  ext b
  rw [PMF.bind_apply, mixPMF_apply, PMF.bind_apply, PMF.bind_apply]
  simp_rw [mixPMF_apply, add_mul, mul_assoc]
  rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]

/-- **Exact mixture amplification for hockey-stick divergence** (Feldman–McMillan–Talwar,
Section 3.2): if `P = p₁ P₀ + p₂ P₁` and `Q = p₂ P₀ + p₁ P₁` with `p₁ + p₂ = 1` and
`p₂ ≤ p₁`, then for any `τ ≥ 0`,
`hockeyStick (1 + (p₁ - p₂) τ) P Q ≤ hockeyStick (1 + τ) P₀ P₁`. -/
theorem hockeyStick_mixPMF_le {p₁ : ℝ} (hp1_half : 1 / 2 ≤ p₁) (hp1_le : p₁ ≤ 1)
    {τ : ℝ} (hτ : 0 ≤ τ) (P₀ P₁ : PMF α) :
    let p₂ := 1 - p₁
    hockeyStick (ENNReal.ofReal (1 + (p₁ - p₂) * τ))
      (mixPMF p₁ (by linarith) hp1_le P₀ P₁)
      (mixPMF p₂ (by linarith) (by linarith) P₀ P₁) ≤
    hockeyStick (ENNReal.ofReal (1 + τ)) P₀ P₁ := by
  intro p₂
  set r : ℝ := 1 + τ
  have hr : 1 ≤ r := by linarith
  have hp2_nonneg : 0 ≤ p₂ := by dsimp only [p₂]; linarith
  have hp1_nonneg : 0 ≤ p₁ := by linarith
  have hp_diff : 0 ≤ p₁ - p₂ := by dsimp only [p₂]; linarith
  have hden_ge_one : 1 ≤ p₂ * r + p₁ := by
    have : p₂ * r + p₁ = 1 + p₂ * τ := by dsimp only [p₂, r]; ring
    linarith [mul_nonneg hp2_nonneg hτ]
  have hden_pos : 0 < p₂ * r + p₁ := by linarith
  set r_exact : ℝ := (p₁ * r + p₂) / (p₂ * r + p₁)
  have hrex_le : r_exact ≤ 1 + (p₁ - p₂) * τ := by
    rw [div_le_iff₀ hden_pos]
    have hdiff : (1 + (p₁ - p₂) * τ) * (p₂ * r + p₁) - (p₁ * r + p₂) =
        (p₁ - p₂) * p₂ * τ ^ 2 := by
      dsimp only [p₂, r]; ring
    nlinarith [mul_nonneg (mul_nonneg hp_diff hp2_nonneg) (sq_nonneg τ)]
  have hanti := hockeyStick_anti (ENNReal.ofReal_le_ofReal hrex_le)
    (mixPMF p₁ (by linarith) hp1_le P₀ P₁)
    (mixPMF p₂ (by linarith) (by linarith) P₀ P₁)
  refine hanti.trans ?_
  rw [hockeyStick, hockeyStick]
  refine tsum_le_tsum fun a => ?_
  have hP0_ne : P₀ a ≠ ⊤ := PMF.apply_ne_top P₀ a
  have hP1_ne : P₁ a ≠ ⊤ := PMF.apply_ne_top P₁ a
  set x0 : ℝ := (P₀ a).toReal
  set x1 : ℝ := (P₁ a).toReal
  have hx0 : 0 ≤ x0 := ENNReal.toReal_nonneg
  have hx1 : 0 ≤ x1 := ENNReal.toReal_nonneg
  have hP0_eq : P₀ a = ENNReal.ofReal x0 := (ENNReal.ofReal_toReal hP0_ne).symm
  have hP1_eq : P₁ a = ENNReal.ofReal x1 := (ENNReal.ofReal_toReal hP1_ne).symm
  have hrex_nonneg : 0 ≤ r_exact := div_nonneg (by nlinarith) hden_pos.le
  rw [mixPMF_apply, mixPMF_apply, hP0_eq, hP1_eq]
  have h1 : ENNReal.ofReal p₁ * ENNReal.ofReal x0 + ENNReal.ofReal (1 - p₁) * ENNReal.ofReal x1 =
      ENNReal.ofReal (p₁ * x0 + p₂ * x1) := by
    rw [← ENNReal.ofReal_mul hp1_nonneg, ← ENNReal.ofReal_mul hp2_nonneg,
      ← ENNReal.ofReal_add (mul_nonneg hp1_nonneg hx0) (mul_nonneg hp2_nonneg hx1)]
  have h2 : ENNReal.ofReal r_exact *
      (ENNReal.ofReal p₂ * ENNReal.ofReal x0 + ENNReal.ofReal (1 - p₂) * ENNReal.ofReal x1) =
      ENNReal.ofReal (r_exact * (p₂ * x0 + p₁ * x1)) := by
    have h1p2 : 1 - p₂ = p₁ := by dsimp only [p₂]; ring
    rw [h1p2, ← ENNReal.ofReal_mul hp2_nonneg, ← ENNReal.ofReal_mul hp1_nonneg,
      ← ENNReal.ofReal_add (mul_nonneg hp2_nonneg hx0) (mul_nonneg hp1_nonneg hx1),
      ← ENNReal.ofReal_mul hrex_nonneg]
  have h3 : ENNReal.ofReal r * ENNReal.ofReal x1 = ENNReal.ofReal (r * x1) :=
    (ENNReal.ofReal_mul (by linarith)).symm
  have h2_nn : 0 ≤ r_exact * (p₂ * x0 + p₁ * x1) :=
    mul_nonneg hrex_nonneg (add_nonneg (mul_nonneg hp2_nonneg hx0) (mul_nonneg hp1_nonneg hx1))
  rw [h1, h2, h3, ← ENNReal.ofReal_sub _ h2_nn,
    ← ENNReal.ofReal_sub _ (mul_nonneg (by linarith) hx1)]
  have halg : (p₁ * x0 + p₂ * x1) - r_exact * (p₂ * x0 + p₁ * x1) =
      ((p₁ - p₂) / (p₂ * r + p₁)) * (x0 - r * x1) := by
    dsimp only [r_exact, p₂]
    field_simp [hden_pos.ne']
    ring
  rw [halg]
  have hcoeff_nonneg : 0 ≤ (p₁ - p₂) / (p₂ * r + p₁) := div_nonneg hp_diff hden_pos.le
  have hcoeff_le_one : (p₁ - p₂) / (p₂ * r + p₁) ≤ 1 := by
    rw [div_le_one hden_pos]
    have : p₁ - p₂ ≤ 1 := by dsimp only [p₂]; linarith
    linarith
  rcases le_or_gt (x0 - r * x1) 0 with hneg | hpos
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hcoeff_nonneg hneg)]
    exact zero_le
  · exact ENNReal.ofReal_le_ofReal (by nlinarith)

end Mixtures

/-! ### Approximate-to-pure LDP coupling lemmas -/

section Coupling

variable {Y : Type*}

/-- Helper: summability and sum `1` of the real-valued mass function of any `PMF Y`. -/
private lemma pmf_toReal_hasSum (μ : PMF Y) : HasSum (fun y => (μ y).toReal) 1 := by
  have hne_top : ∑' y, μ y ≠ ⊤ := by rw [μ.tsum_coe]; exact ENNReal.one_ne_top
  have hsumm : Summable (fun y => (μ y).toReal) := ENNReal.summable_toReal hne_top
  have hval : ∑' y, (μ y).toReal = 1 := by
    rw [← ENNReal.tsum_toReal_eq (fun y => PMF.apply_ne_top μ y), μ.tsum_coe, ENNReal.toReal_one]
  exact hval ▸ hsumm.hasSum

/-- Helper: constructing a `PMF Y` from a nonnegative real-valued function with sum `1`. -/
private noncomputable def pmfOfReal (f : Y → ℝ) (hf0 : ∀ y, 0 ≤ f y) (hf1 : HasSum f 1) :
    PMF Y :=
  ⟨fun y => ENNReal.ofReal (f y), by
    have hsum : ∑' y, ENNReal.ofReal (f y) = 1 := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hf0 hf1.summable, hf1.tsum_eq, ENNReal.ofReal_one]
    exact hsum ▸ CompleteLattice.summable.hasSum⟩

/-- Helper: `hockeyStick (ofReal c) μ ν` equals
`ofReal (∑' y, max ((μ y).toReal - c * (ν y).toReal) 0)`. -/
private lemma hockeyStick_eq_ofReal_tsum {c : ℝ} (hc : 0 ≤ c) (μ ν : PMF Y) :
    hockeyStick (ENNReal.ofReal c) μ ν =
      ENNReal.ofReal (∑' y, max ((μ y).toReal - c * (ν y).toReal) 0) := by
  have hterm (y : Y) :
      μ y - ENNReal.ofReal c * ν y = ENNReal.ofReal (max ((μ y).toReal - c * (ν y).toReal) 0) := by
    have hμ := (ENNReal.ofReal_toReal (PMF.apply_ne_top μ y)).symm
    have hν := (ENNReal.ofReal_toReal (PMF.apply_ne_top ν y)).symm
    conv_lhs =>
      rw [hμ, hν, ← ENNReal.ofReal_mul hc,
        ← ENNReal.ofReal_sub _ (mul_nonneg hc ENNReal.toReal_nonneg)]
    rcases le_total 0 ((μ y).toReal - c * (ν y).toReal) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
  have hsumm : Summable (fun y => max ((μ y).toReal - c * (ν y).toReal) 0) := by
    refine Summable.of_nonneg_of_le (fun _ => le_max_right _ _) (fun y => ?_)
      (pmf_toReal_hasSum μ).summable
    exact max_le (sub_le_self _ (mul_nonneg hc ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg
  rw [hockeyStick]
  simp_rw [hterm]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ => le_max_right _ _) hsumm).symm

/-- Helper: converting `hockeyStick (ofReal c) μ ν ≤ ofReal δ` into a real `tsum` bound. -/
private lemma tsum_max_sub_le_of_hockeyStick {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) {μ ν : PMF Y}
    (h : hockeyStick (ENNReal.ofReal c) μ ν ≤ ENNReal.ofReal δ) :
    ∑' y, max ((μ y).toReal - c * (ν y).toReal) 0 ≤ δ := by
  rw [hockeyStick_eq_ofReal_tsum hc] at h
  have hnonneg : 0 ≤ ∑' y, max ((μ y).toReal - c * (ν y).toReal) 0 :=
    tsum_nonneg fun _ => le_max_right _ _
  exact (ENNReal.ofReal_le_ofReal_iff hδ).mp h

/-- **Coupling Lemma A (midpoint-preserving pure-LDP approximation)**:
given two distributions `μ₀, μ₁ : PMF Y` that are `(ε₀, δ₀)`-indistinguishable in both
directions (`ε₀ ≥ 0`, `δ₀ ≥ 0`), there exist distributions `ν₀, ν₁ : PMF Y` such that:
1. `ν₀` and `ν₁` are `(ε₀, 0)`-indistinguishable;
2. `ν₀ + ν₁ = μ₀ + μ₁` pointwise (exact midpoint preservation);
3. `hockeyStick 1 μ₀ ν₀ ≤ δ₀ / (exp ε₀ + 1)` and `hockeyStick 1 μ₁ ν₁ ≤ δ₀ / (exp ε₀ + 1)`. -/
theorem exists_pure_pair_of_hockeyStick_le {ε₀ δ₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀)
    (μ₀ μ₁ : PMF Y)
    (h01 : hockeyStick (ENNReal.ofReal (Real.exp ε₀)) μ₀ μ₁ ≤ ENNReal.ofReal δ₀)
    (h10 : hockeyStick (ENNReal.ofReal (Real.exp ε₀)) μ₁ μ₀ ≤ ENNReal.ofReal δ₀) :
    ∃ ν₀ ν₁ : PMF Y,
      (∀ y, ν₀ y ≤ ENNReal.ofReal (Real.exp ε₀) * ν₁ y) ∧
      (∀ y, ν₁ y ≤ ENNReal.ofReal (Real.exp ε₀) * ν₀ y) ∧
      (∀ y, ν₀ y + ν₁ y = μ₀ y + μ₁ y) ∧
      hockeyStick 1 μ₀ ν₀ ≤ ENNReal.ofReal (δ₀ / (Real.exp ε₀ + 1)) ∧
      hockeyStick 1 μ₁ ν₁ ≤ ENNReal.ofReal (δ₀ / (Real.exp ε₀ + 1)) := by
  set E : ℝ := Real.exp ε₀
  have hE1 : 1 ≤ E := Real.one_le_exp hε₀
  have hEpos : 0 < E := by linarith
  have hEp1 : 0 < E + 1 := by linarith
  set Δ : ℝ := (E - 1) / (E + 1)
  have hΔ0 : 0 ≤ Δ := div_nonneg (by linarith) hEp1.le
  have hΔ1 : Δ ≤ 1 := by
    rw [div_le_one hEp1]; linarith
  let p0 : Y → ℝ := fun y => (μ₀ y).toReal
  let p1 : Y → ℝ := fun y => (μ₁ y).toReal
  have hp0_sum : HasSum p0 1 := pmf_toReal_hasSum μ₀
  have hp1_sum : HasSum p1 1 := pmf_toReal_hasSum μ₁
  let m : Y → ℝ := fun y => (p0 y + p1 y) / 2
  let d : Y → ℝ := fun y => (p0 y - p1 y) / 2
  have hm0 : ∀ y, 0 ≤ m y := fun y => by
    dsimp only [m, p0, p1]; linarith [ENNReal.toReal_nonneg (a := μ₀ y),
      ENNReal.toReal_nonneg (a := μ₁ y)]
  have hm_sum : HasSum m 1 := by
    have := (hp0_sum.add hp1_sum).div_const 2
    simpa [m] using this
  have hd_sum : HasSum d 0 := by
    have := (hp0_sum.sub hp1_sum).div_const 2
    simpa [d] using this
  -- Clipped signed difference `td y ∈ [-Δ m y, Δ m y]`
  let td : Y → ℝ := fun y => max (-(Δ * m y)) (min (Δ * m y) (d y))
  have htd_abs : ∀ y, |td y| ≤ Δ * m y := fun y => by
    rw [abs_le]
    have hΔm : 0 ≤ Δ * m y := mul_nonneg hΔ0 (hm0 y)
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have htd_summ : Summable td :=
    Summable.of_norm_bounded (hm_sum.summable.mul_left Δ) fun y => by
      simpa [Real.norm_eq_abs] using htd_abs y
  -- Excess identities relating `(d - Δ m)_+` and `(-Δ m - d)_+` to hockey-stick divergences
  have hpos_excess_eq : ∀ y, max (d y - td y) 0 = max (p0 y - E * p1 y) 0 / (E + 1) := fun y => by
    have hcalc : d y - Δ * m y = (p0 y - E * p1 y) / (E + 1) := by
      dsimp only [d, m, Δ]; field_simp [hEp1.ne']; ring
    have hΔm : 0 ≤ Δ * m y := mul_nonneg hΔ0 (hm0 y)
    rcases le_total (d y) (Δ * m y) with hle | hge
    · have hmin : min (Δ * m y) (d y) = d y := min_eq_right hle
      have htd_ge : d y ≤ td y := by dsimp only [td]; rw [hmin]; exact le_max_right _ _
      rw [max_eq_right (sub_nonpos.mpr htd_ge)]
      have hnum : p0 y - E * p1 y ≤ 0 := by
        have h1 : (p0 y - E * p1 y) / (E + 1) ≤ 0 := hcalc ▸ sub_nonpos.mpr hle
        nlinarith [div_mul_cancel₀ (p0 y - E * p1 y) hEp1.ne']
      rw [max_eq_right hnum, zero_div]
    · have htd_eq : td y = Δ * m y := by
        dsimp only [td]; rw [min_eq_left hge, max_eq_right (by linarith)]
      rw [htd_eq, hcalc]
      have hnonneg : 0 ≤ p0 y - E * p1 y := by
        have h1 : 0 ≤ (p0 y - E * p1 y) / (E + 1) := hcalc ▸ sub_nonneg.mpr hge
        nlinarith [div_mul_cancel₀ (p0 y - E * p1 y) hEp1.ne']
      rw [max_eq_left (div_nonneg hnonneg hEp1.le), max_eq_left hnonneg]
  have hneg_excess_eq : ∀ y, max (td y - d y) 0 = max (p1 y - E * p0 y) 0 / (E + 1) := fun y => by
    have hcalc : -(Δ * m y) - d y = (p1 y - E * p0 y) / (E + 1) := by
      dsimp only [d, m, Δ]; field_simp [hEp1.ne']; ring
    have hΔm : 0 ≤ Δ * m y := mul_nonneg hΔ0 (hm0 y)
    rcases le_total (-(Δ * m y)) (d y) with hle | hge
    · have htd_le : td y ≤ d y := by
        dsimp only [td]; exact max_le hle (min_le_right _ _)
      rw [max_eq_right (sub_nonpos.mpr htd_le)]
      have hnum : p1 y - E * p0 y ≤ 0 := by
        have h1 : (p1 y - E * p0 y) / (E + 1) ≤ 0 := hcalc ▸ sub_nonpos.mpr hle
        nlinarith [div_mul_cancel₀ (p1 y - E * p0 y) hEp1.ne']
      rw [max_eq_right hnum, zero_div]
    · have htd_eq : td y = -(Δ * m y) := by
        dsimp only [td]; rw [min_eq_right (by linarith), max_eq_left hge]
      rw [htd_eq, hcalc]
      have hnonneg : 0 ≤ p1 y - E * p0 y := by
        have h1 : 0 ≤ (p1 y - E * p0 y) / (E + 1) := hcalc ▸ sub_nonneg.mpr hge
        nlinarith [div_mul_cancel₀ (p1 y - E * p0 y) hEp1.ne']
      rw [max_eq_left (div_nonneg hnonneg hEp1.le), max_eq_left hnonneg]
  have hpos_summ : Summable (fun y => max (d y - td y) 0) := by
    refine Summable.of_nonneg_of_le (fun _ => le_max_right _ _) (fun y => ?_)
      (hp0_sum.summable.div_const (E + 1))
    rw [hpos_excess_eq]
    exact div_le_div_of_nonneg_right
      (max_le (sub_le_self _ (mul_nonneg hEpos.le ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg)
      hEp1.le
  have hneg_summ : Summable (fun y => max (td y - d y) 0) := by
    refine Summable.of_nonneg_of_le (fun _ => le_max_right _ _) (fun y => ?_)
      (hp1_sum.summable.div_const (E + 1))
    rw [hneg_excess_eq]
    exact div_le_div_of_nonneg_right
      (max_le (sub_le_self _ (mul_nonneg hEpos.le ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg)
      hEp1.le
  have hpos_le : ∑' y, max (d y - td y) 0 ≤ δ₀ / (E + 1) := by
    simp_rw [hpos_excess_eq]
    rw [tsum_div_const]
    exact div_le_div_of_nonneg_right (tsum_max_sub_le_of_hockeyStick hEpos.le hδ₀ h01) hEp1.le
  have hneg_le : ∑' y, max (td y - d y) 0 ≤ δ₀ / (E + 1) := by
    simp_rw [hneg_excess_eq]
    rw [tsum_div_const]
    exact div_le_div_of_nonneg_right (tsum_max_sub_le_of_hockeyStick hEpos.le hδ₀ h10) hEp1.le
  -- Balance `tsum td` to `0` by scaling either the positive or negative part of `td`
  let tdPos : Y → ℝ := fun y => max (td y) 0
  let tdNeg : Y → ℝ := fun y => max (-td y) 0
  have htdPos_summ : Summable tdPos :=
    Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun y => max_le ((le_abs_self _).trans (htd_abs y)) (mul_nonneg hΔ0 (hm0 y)))
      (hm_sum.summable.mul_left Δ)
  have htdNeg_summ : Summable tdNeg :=
    Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun y => max_le ((neg_le_abs _).trans (htd_abs y)) (mul_nonneg hΔ0 (hm0 y)))
      (hm_sum.summable.mul_left Δ)
  have htd_split : ∀ y, td y = tdPos y - tdNeg y := fun y => by
    dsimp only [tdPos, tdNeg]
    rcases le_total 0 (td y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
  have hs_split : ∑' y, td y = (∑' y, tdPos y) - (∑' y, tdNeg y) := by
    rw [tsum_congr htd_split]
    exact htdPos_summ.tsum_sub htdNeg_summ
  have hs_excess : ∑' y, td y =
      (∑' y, max (td y - d y) 0) - (∑' y, max (d y - td y) 0) := by
    have hdiff : ∀ y, td y - d y = max (td y - d y) 0 - max (d y - td y) 0 := fun y => by
      rcases le_total (d y) (td y) with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_sub, neg_sub]
    have hts : ∑' y, (td y - d y) = (∑' y, td y) - 0 := by
      rw [htd_summ.tsum_sub hd_sum.summable, hd_sum.tsum_eq]
    rw [sub_zero] at hts
    rw [← hts, tsum_congr hdiff]
    exact hneg_summ.tsum_sub hpos_summ
  -- Construct balanced `td'` with `|td' y| ≤ Δ m y`, `HasSum td' 0`, and TV bound
  have hexists_td' : ∃ td' : Y → ℝ,
      (∀ y, |td' y| ≤ Δ * m y) ∧
      HasSum td' 0 ∧
      ∑' y, max (d y - td' y) 0 ≤ δ₀ / (E + 1) := by
    set s := ∑' y, td y
    rcases lt_trichotomy s 0 with hs_neg | hs_zero | hs_pos
    · -- `s < 0`: scale `tdNeg` down by `c = 1 + s / ∑ tdNeg ∈ [0, 1]`
      have hNeg_pos : 0 < ∑' y, tdNeg y := by
        have hPos_nn : 0 ≤ ∑' y, tdPos y := tsum_nonneg fun _ => le_max_right _ _
        linarith [hs_split]
      set c : ℝ := 1 + s / ∑' y, tdNeg y
      have hc0 : 0 ≤ c := by
        have hPos_nn : 0 ≤ ∑' y, tdPos y := tsum_nonneg fun _ => le_max_right _ _
        have : ∑' y, tdPos y = ∑' y, tdNeg y + s := by linarith [hs_split]
        dsimp only [c]
        rw [one_add_div hNeg_pos.ne']
        exact div_nonneg (by linarith) hNeg_pos.le
      have hc1 : c ≤ 1 := by
        dsimp only [c]
        linarith [div_neg_of_neg_of_pos hs_neg hNeg_pos]
      let td' : Y → ℝ := fun y => tdPos y - c * tdNeg y
      have htd'_abs : ∀ y, |td' y| ≤ Δ * m y := fun y => by
        dsimp only [td', tdPos, tdNeg]
        rcases le_total 0 (td y) with h | h
        · have : max (-td y) 0 = 0 := max_eq_right (by linarith)
          rw [this, mul_zero, sub_zero, max_eq_left h]
          exact htd_abs y
        · have : max (td y) 0 = 0 := max_eq_right h
          rw [this, zero_sub, max_eq_left (by linarith), abs_neg,
            abs_of_nonneg (mul_nonneg hc0 (by linarith))]
          calc c * (-td y) ≤ 1 * (-td y) := mul_le_mul_of_nonneg_right hc1 (by linarith)
            _ = |td y| := by rw [one_mul, abs_of_nonpos h]
            _ ≤ Δ * m y := htd_abs y
      have htd'_sum : HasSum td' 0 := by
        have h1 := htdPos_summ.hasSum.sub (htdNeg_summ.hasSum.mul_left c)
        have hval : (∑' y, tdPos y) - c * (∑' y, tdNeg y) = 0 := by
          dsimp only [c]
          field_simp [hNeg_pos.ne']
          linarith [hs_split]
        exact hval ▸ h1
      have htv : ∑' y, max (d y - td' y) 0 ≤ δ₀ / (E + 1) := by
        have hle : ∀ y, max (d y - td' y) 0 ≤ max (d y - td y) 0 := fun y => by
          have htd_le_td' : td y ≤ td' y := by
            rw [htd_split]
            dsimp only [td']
            have : 0 ≤ tdNeg y := le_max_right _ _
            nlinarith
          exact max_le_max_right 0 (sub_le_sub_left htd_le_td' (d y))
        exact ((Summable.of_nonneg_of_le (fun _ => le_max_right _ _) hle hpos_summ).tsum_le_tsum
          hle hpos_summ).trans hpos_le
      exact ⟨td', htd'_abs, htd'_sum, htv⟩
    · -- `s = 0`: `td' = td` already sums to `0`!
      exact ⟨td, htd_abs, hs_zero ▸ htd_summ.hasSum, hpos_le⟩
    · -- `s > 0`: scale `tdPos` down by `c = 1 - s / ∑ tdPos ∈ [0, 1]`
      have hPos_pos : 0 < ∑' y, tdPos y := by
        have hNeg_nn : 0 ≤ ∑' y, tdNeg y := tsum_nonneg fun _ => le_max_right _ _
        linarith [hs_split]
      set c : ℝ := 1 - s / ∑' y, tdPos y
      have hc0 : 0 ≤ c := by
        have hNeg_nn : 0 ≤ ∑' y, tdNeg y := tsum_nonneg fun _ => le_max_right _ _
        dsimp only [c]
        rw [one_sub_div hPos_pos.ne']
        exact div_nonneg (by linarith [hs_split]) hPos_pos.le
      have hc1 : c ≤ 1 := by
        dsimp only [c]
        linarith [div_pos hs_pos hPos_pos]
      let td' : Y → ℝ := fun y => c * tdPos y - tdNeg y
      have htd'_abs : ∀ y, |td' y| ≤ Δ * m y := fun y => by
        dsimp only [td', tdPos, tdNeg]
        rcases le_total 0 (td y) with h | h
        · have : max (-td y) 0 = 0 := max_eq_right (by linarith)
          rw [this, sub_zero, max_eq_left h, abs_of_nonneg (mul_nonneg hc0 h)]
          calc c * td y ≤ 1 * td y := mul_le_mul_of_nonneg_right hc1 h
            _ ≤ Δ * m y := by rw [one_mul]; exact (le_abs_self _).trans (htd_abs y)
        · have : max (td y) 0 = 0 := max_eq_right h
          rw [this, mul_zero, zero_sub, max_eq_left (by linarith), abs_neg,
            abs_of_nonneg (by linarith)]
          simpa [abs_of_nonpos h] using htd_abs y
      have htd'_sum : HasSum td' 0 := by
        have h1 := (htdPos_summ.hasSum.mul_left c).sub htdNeg_summ.hasSum
        have hval : c * (∑' y, tdPos y) - (∑' y, tdNeg y) = 0 := by
          dsimp only [c]
          field_simp [hPos_pos.ne']
          linarith [hs_split]
        exact hval ▸ h1
      have htv : ∑' y, max (d y - td' y) 0 ≤ δ₀ / (E + 1) := by
        have hpt : ∀ y, max (d y - td' y) 0 =
            max (d y - td y) 0 + (1 - c) * tdPos y := fun y => by
          rcases le_or_gt (td y) 0 with h | h
          · have htp : tdPos y = 0 := max_eq_right h
            have htd'_eq : td' y = td y := by
              rw [htd_split]
              dsimp only [td']
              rw [htp, mul_zero]
            rw [htd'_eq, htp, mul_zero, add_zero]
          · have htn : tdNeg y = 0 := max_eq_right (by linarith)
            have htp : tdPos y = td y := max_eq_left h.le
            have htd'_eq : td' y = c * td y := by dsimp only [td']; rw [htp, htn, sub_zero]
            have hge_d : td y ≤ d y := by
              have hΔm : 0 ≤ Δ * m y := mul_nonneg hΔ0 (hm0 y)
              have h1 : -(Δ * m y) ≤ min (Δ * m y) (d y) := by
                by_contra hlt
                push Not at hlt
                have htd_neg : td y = -(Δ * m y) := max_eq_left hlt.le
                linarith
              have htd_eq : td y = min (Δ * m y) (d y) := max_eq_right h1
              rw [htd_eq]
              exact min_le_right _ _
            rw [htd'_eq, htp, max_eq_left (by nlinarith), max_eq_left (sub_nonneg.mpr hge_d)]
            ring
        rw [tsum_congr hpt, hpos_summ.tsum_add (htdPos_summ.mul_left (1 - c)), tsum_mul_left]
        have hterm : (1 - c) * ∑' y, tdPos y = s := by
          dsimp only [c]
          field_simp [hPos_pos.ne']
          ring
        rw [hterm]
        linarith [hs_excess, hneg_le]
      exact ⟨td', htd'_abs, htd'_sum, htv⟩
  obtain ⟨td', htd'_abs, htd'_sum, htv0⟩ := hexists_td'
  -- Define `ν₀ = m + td'` and `ν₁ = m - td'`
  let q0 : Y → ℝ := fun y => m y + td' y
  let q1 : Y → ℝ := fun y => m y - td' y
  have hq0_nn : ∀ y, 0 ≤ q0 y := fun y => by
    have h1 := (abs_le.mp (htd'_abs y)).1
    have h2 : Δ * m y ≤ m y := mul_le_of_le_one_left (hm0 y) hΔ1
    dsimp only [q0]; linarith
  have hq1_nn : ∀ y, 0 ≤ q1 y := fun y => by
    have h1 := (abs_le.mp (htd'_abs y)).2
    have h2 : Δ * m y ≤ m y := mul_le_of_le_one_left (hm0 y) hΔ1
    dsimp only [q1]; linarith
  have hq0_sum : HasSum q0 1 := by simpa [q0] using hm_sum.add htd'_sum
  have hq1_sum : HasSum q1 1 := by simpa [q1] using hm_sum.sub htd'_sum
  let ν₀ : PMF Y := pmfOfReal q0 hq0_nn hq0_sum
  let ν₁ : PMF Y := pmfOfReal q1 hq1_nn hq1_sum
  have hν₀_toReal : ∀ y, (ν₀ y).toReal = q0 y := fun y => ENNReal.toReal_ofReal (hq0_nn y)
  have hν₁_toReal : ∀ y, (ν₁ y).toReal = q1 y := fun y => ENNReal.toReal_ofReal (hq1_nn y)
  refine ⟨ν₀, ν₁, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    change ENNReal.ofReal (q0 y) ≤ ENNReal.ofReal E * ENNReal.ofReal (q1 y)
    rw [← ENNReal.ofReal_mul hEpos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := (abs_le.mp (htd'_abs y)).2
    dsimp only [q0, q1, Δ] at h2 ⊢
    rw [div_mul_eq_mul_div, le_div_iff₀ hEp1] at h2
    linarith
  · intro y
    change ENNReal.ofReal (q1 y) ≤ ENNReal.ofReal E * ENNReal.ofReal (q0 y)
    rw [← ENNReal.ofReal_mul hEpos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (abs_le.mp (htd'_abs y)).1
    dsimp only [q0, q1, Δ] at h1 ⊢
    rw [neg_le, div_mul_eq_mul_div, le_div_iff₀ hEp1] at h1
    linarith
  · intro y
    change ENNReal.ofReal (q0 y) + ENNReal.ofReal (q1 y) = μ₀ y + μ₁ y
    rw [← ENNReal.ofReal_add (hq0_nn y) (hq1_nn y)]
    have hadd : q0 y + q1 y = p0 y + p1 y := by dsimp only [q0, q1, m]; ring
    rw [hadd, ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top μ₀ y),
      ENNReal.ofReal_toReal (PMF.apply_ne_top μ₁ y)]
  · rw [← ENNReal.ofReal_one, hockeyStick_eq_ofReal_tsum zero_le_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff : ∀ y, p0 y - 1 * (ν₀ y).toReal = d y - td' y := fun y => by
      rw [one_mul, hν₀_toReal]; dsimp only [q0, m, d]; ring
    simpa only [p0, hdiff] using htv0
  · rw [hockeyStick_one_comm, ← ENNReal.ofReal_one, hockeyStick_eq_ofReal_tsum zero_le_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff : ∀ y, (ν₁ y).toReal - 1 * p1 y = d y - td' y := fun y => by
      rw [one_mul, hν₁_toReal]; dsimp only [q1, m, d]; ring
    simpa only [p1, hdiff] using htv0

/-- **Coupling Lemma B (clones lower-bound approximation)**:
given `μ₀, μ₁, μ : PMF Y` with `hockeyStick (exp ε₀) μ₀ μ ≤ δ₀` and
`hockeyStick (exp ε₀) μ₁ μ ≤ δ₀` (`ε₀ ≥ 0`, `δ₀ ≥ 0`), there exists a distribution `ν : PMF Y`
satisfying:
1. `exp (-ε₀) / 2 · (μ₀ y + μ₁ y) ≤ ν y` for all `y`;
2. `hockeyStick 1 μ ν ≤ exp (-ε₀) · δ₀`. -/
theorem exists_lower_bounded_of_hockeyStick_le {ε₀ δ₀ : ℝ} (hε₀ : 0 ≤ ε₀) (hδ₀ : 0 ≤ δ₀)
    (μ₀ μ₁ μ : PMF Y)
    (h0 : hockeyStick (ENNReal.ofReal (Real.exp ε₀)) μ₀ μ ≤ ENNReal.ofReal δ₀)
    (h1 : hockeyStick (ENNReal.ofReal (Real.exp ε₀)) μ₁ μ ≤ ENNReal.ofReal δ₀) :
    ∃ ν : PMF Y,
      (∀ y, ENNReal.ofReal (Real.exp (-ε₀) / 2) * (μ₀ y + μ₁ y) ≤ ν y) ∧
      hockeyStick 1 μ ν ≤ ENNReal.ofReal (Real.exp (-ε₀) * δ₀) := by
  set p : ℝ := Real.exp (-ε₀)
  have hp_pos : 0 < p := Real.exp_pos _
  have hp_le1 : p ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hE_pos : 0 < Real.exp ε₀ := Real.exp_pos _
  let L : Y → ℝ := fun y => (p / 2) * ((μ₀ y).toReal + (μ₁ y).toReal)
  have hL0 : ∀ y, 0 ≤ L y := fun y =>
    mul_nonneg (by positivity) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hL_sum : HasSum L p := by
    have hadd := (pmf_toReal_hasSum μ₀).add (pmf_toReal_hasSum μ₁)
    have hmul := hadd.mul_left (p / 2)
    have hval : (p / 2) * (1 + 1) = p := by ring
    exact hval ▸ hmul
  have hμ_sum : HasSum (fun y => (μ y).toReal) 1 := pmf_toReal_hasSum μ
  let a : Y → ℝ := fun y => max (L y - (μ y).toReal) 0
  let b : Y → ℝ := fun y => max ((μ y).toReal - L y) 0
  have ha_summ : Summable a :=
    Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun y => max_le (sub_le_self _ ENNReal.toReal_nonneg) (hL0 y)) hL_sum.summable
  have hb_summ : Summable b :=
    Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
      (fun y => max_le (sub_le_self _ (hL0 y)) ENNReal.toReal_nonneg) hμ_sum.summable
  set γ : ℝ := ∑' y, a y
  set S : ℝ := ∑' y, b y
  have hγ_nn : 0 ≤ γ := tsum_nonneg fun _ => le_max_right _ _
  have hdiff_sum : S - γ = 1 - p := by
    have hpt : ∀ y, b y - a y = (μ y).toReal - L y := fun y => by
      dsimp only [a, b]
      rcases le_total (L y) (μ y).toReal with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_sub, neg_sub]
    rw [← hb_summ.tsum_sub ha_summ]
    simp_rw [hpt]
    rw [hμ_sum.summable.tsum_sub hL_sum.summable, hμ_sum.tsum_eq, hL_sum.tsum_eq]
  have hγ_le_S : γ ≤ S := by linarith
  have hγ_bound : γ ≤ p * δ₀ := by
    have hpt : ∀ y, a y ≤ (p / 2) * max ((μ₀ y).toReal - Real.exp ε₀ * (μ y).toReal) 0 +
        (p / 2) * max ((μ₁ y).toReal - Real.exp ε₀ * (μ y).toReal) 0 := fun y => by
      have hmul_pE : p * Real.exp ε₀ = 1 := by
        dsimp only [p]; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hsplit : L y - (μ y).toReal =
          (p / 2) * ((μ₀ y).toReal - Real.exp ε₀ * (μ y).toReal) +
          (p / 2) * ((μ₁ y).toReal - Real.exp ε₀ * (μ y).toReal) := by
        dsimp only [L]
        calc (p / 2) * ((μ₀ y).toReal + (μ₁ y).toReal) - (μ y).toReal
            = (p / 2) * ((μ₀ y).toReal + (μ₁ y).toReal) - p * Real.exp ε₀ * (μ y).toReal := by
              rw [hmul_pE, one_mul]
          _ = _ := by ring
      dsimp only [a]
      rw [hsplit]
      refine max_le (add_le_add
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)))
        (add_nonneg (mul_nonneg (by positivity) (le_max_right _ _))
          (mul_nonneg (by positivity) (le_max_right _ _)))
    have hs0 : Summable (fun y => max ((μ₀ y).toReal - Real.exp ε₀ * (μ y).toReal) 0) :=
      Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
        (fun y => max_le (sub_le_self _ (mul_nonneg hE_pos.le ENNReal.toReal_nonneg))
          ENNReal.toReal_nonneg) (pmf_toReal_hasSum μ₀).summable
    have hs1 : Summable (fun y => max ((μ₁ y).toReal - Real.exp ε₀ * (μ y).toReal) 0) :=
      Summable.of_nonneg_of_le (fun _ => le_max_right _ _)
        (fun y => max_le (sub_le_self _ (mul_nonneg hE_pos.le ENNReal.toReal_nonneg))
          ENNReal.toReal_nonneg) (pmf_toReal_hasSum μ₁).summable
    have hsum_le := ha_summ.tsum_le_tsum hpt ((hs0.mul_left (p / 2)).add (hs1.mul_left (p / 2)))
    rw [(hs0.mul_left (p / 2)).tsum_add (hs1.mul_left (p / 2)), tsum_mul_left, tsum_mul_left]
      at hsum_le
    have hb0 := tsum_max_sub_le_of_hockeyStick hE_pos.le hδ₀ h0
    have hb1 := tsum_max_sub_le_of_hockeyStick hE_pos.le hδ₀ h1
    nlinarith
  rcases eq_or_lt_of_le hγ_nn with hγ0 | hγ_pos
  · -- `γ = 0`: `μ` already satisfies `L y ≤ (μ y).toReal` everywhere!
    refine ⟨μ, fun y => ?_, by rw [hockeyStick_self le_rfl]; exact zero_le⟩
    have ha0 : a y = 0 := by
      have hle : a y ≤ ∑' z, a z := ha_summ.le_tsum y (fun _ _ => le_max_right _ _)
      have : 0 ≤ a y := le_max_right _ _
      linarith [hγ0]
    have hL_le : L y ≤ (μ y).toReal := by
      have : L y - (μ y).toReal ≤ 0 := (max_le_iff.mp (le_of_eq ha0)).1
      linarith
    calc ENNReal.ofReal (p / 2) * (μ₀ y + μ₁ y)
        = ENNReal.ofReal (L y) := by
          dsimp only [L]
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (PMF.apply_ne_top μ₀ y),
            ENNReal.ofReal_toReal (PMF.apply_ne_top μ₁ y)]
      _ ≤ ENNReal.ofReal (μ y).toReal := ENNReal.ofReal_le_ofReal hL_le
      _ = μ y := ENNReal.ofReal_toReal (PMF.apply_ne_top μ y)
  · -- `γ > 0`: shift mass `γ` from surplus `b` to deficit `a`
    have hS_pos : 0 < S := lt_of_lt_of_le hγ_pos hγ_le_S
    set θ : ℝ := γ / S
    have hθ0 : 0 ≤ θ := div_nonneg hγ_pos.le hS_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hS_pos).mpr hγ_le_S
    let q : Y → ℝ := fun y => (μ y).toReal + a y - θ * b y
    have hL_le_q : ∀ y, L y ≤ q y := fun y => by
      dsimp only [q, a, b]
      rcases le_total (μ y).toReal (L y) with h | h
      · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; linarith
      · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
        nlinarith
    have hq_nn : ∀ y, 0 ≤ q y := fun y => (hL0 y).trans (hL_le_q y)
    have hq_sum : HasSum q 1 := by
      have h1 := (hμ_sum.add ha_summ.hasSum).sub (hb_summ.hasSum.mul_left θ)
      have hval : 1 + γ - θ * S = 1 := by
        dsimp only [θ]; field_simp [hS_pos.ne']; ring
      exact hval ▸ h1
    let ν : PMF Y := pmfOfReal q hq_nn hq_sum
    refine ⟨ν, fun y => ?_, ?_⟩
    · calc ENNReal.ofReal (p / 2) * (μ₀ y + μ₁ y)
          = ENNReal.ofReal (L y) := by
            dsimp only [L]
            rw [ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
              ENNReal.ofReal_toReal (PMF.apply_ne_top μ₀ y),
              ENNReal.ofReal_toReal (PMF.apply_ne_top μ₁ y)]
        _ ≤ ENNReal.ofReal (q y) := ENNReal.ofReal_le_ofReal (hL_le_q y)
    · rw [hockeyStick_one_comm, ← ENNReal.ofReal_one, hockeyStick_eq_ofReal_tsum zero_le_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpt : ∀ y, max ((ν y).toReal - 1 * (μ y).toReal) 0 = a y := fun y => by
        rw [one_mul, show (ν y).toReal = q y from ENNReal.toReal_ofReal (hq_nn y)]
        dsimp only [q, a, b]
        rcases le_total (μ y).toReal (L y) with h | h
        · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
          simp [max_eq_left (sub_nonneg.mpr h)]
        · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
          have hnonpos : (μ y).toReal + 0 - θ * ((μ y).toReal - L y) - (μ y).toReal ≤ 0 := by
            nlinarith [mul_nonneg hθ0 (sub_nonneg.mpr h)]
          exact max_eq_right hnonpos
      simp_rw [hpt]
      exact hγ_bound

end Coupling

end Papers.arxiv_2509_01253
