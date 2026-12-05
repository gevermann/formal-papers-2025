module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Chornomaz, Yonatan Koren, Shay
   Moran, Tom Waknine, "Agnostic Learning under Targeted Poisoning: Optimal Rates and the Role
   of Randomness", arXiv:2506.03075 (v1), https://arxiv.org/abs/2506.03075. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03075.VCUpperBound
public import Papers.arxiv_2506_03075.VCLowerBound
import Mathlib.Algebra.BigOperators.Fin

/-!
# Intended-Domain VC Classes, Joint Non-Vacuity Witnesses, and Errata Counterexamples

Concrete Vapnik–Chervonenkis concept classes on $\mathbb{R}$, joint non-vacuity witnesses for the
simultaneous upper- and lower-bound regimes, and sharp repaired bounds with compiling real-carrier
counterexamples for every statement discrepancy in `arXiv:2506.03075v1`, under standard Lean axioms.

## Main declarations
- `Papers.arxiv-2506.03075.closedHalfRayClass`, `Papers.arxiv-2506.03075.atMostCardClass`,
  `Papers.arxiv-2506.03075.hasVCDim_closedHalfRayClass`,
  `Papers.arxiv-2506.03075.hasVCDim_atMostCardClass`,
  `Papers.arxiv-2506.03075.exists_joint_regime_of_hasVCDim`,
  `Papers.arxiv-2506.03075.exists_intended_domain_joint_witness`.
- `Papers.arxiv-2506.03075.two_pow_card_le_card_of_shatters`,
  `Papers.arxiv-2506.03075.counterexample_sauer_printed_binomial_index`,
  `Papers.arxiv-2506.03075.predStability_le_two_mul_advLoss`,
  `Papers.arxiv-2506.03075.predStability_ofMarginal_le_advLoss`,
  `Papers.arxiv-2506.03075.antiCoupledLearner`,
  `Papers.arxiv-2506.03075.counterexample_predStability_gt_advLoss`.
- `Papers.arxiv-2506.03075.twoPointEmb`, `Papers.arxiv-2506.03075.featureDetectorLearner`,
  `Papers.arxiv-2506.03075.counterexample_oblExcessError_gt_funcOblExcess`,
  `Papers.arxiv-2506.03075.constClass`, `Papers.arxiv-2506.03075.hasVCDim_constClass`,
  `Papers.arxiv-2506.03075.rampLearner`,
  `Papers.arxiv-2506.03075.counterexample_lower_bound_duplicated_optLoss`.

## Source correspondence
`arXiv-version.tex` (`arXiv:2506.03075v1`): Section 4
(`\label{Lem:Sauer}`, line 764), Section 5 (`\label{Thm:Main-Result}`, lines 804–813), Section 5.1.1
(line 856), Section 5.1.2 (`\eqref{eq-excess}`, line 1293; `\label{Lem:Lower}`, lines 1514 & 1518).

## Formalization Notes
Compiling real-carrier counterexamples and sharp repairs for `README.md#formalization-notes`:
1. Lemma 4 (`\label{Lem:Sauer}`, line 764): `counterexample_sauer_printed_binomial_index`.
2. Section 5.1.1 remark (line 856): `predStability_le_two_mul_advLoss`,
   `predStability_ofMarginal_le_advLoss`, `counterexample_predStability_gt_advLoss`.
3. Section 5.1.2 `\eqref{eq-excess}` (line 1293): `counterexample_oblExcessError_gt_funcOblExcess`.
4. Lemma 14 (`\label{Lem:Lower}`, lines 1514 & 1518):
   `counterexample_lower_bound_duplicated_optLoss`.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2506_03075
open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
/-! ### 1. Concrete VC Concept Classes on $\mathbb{R}$ and Joint Non-Vacuity Witnesses -/
private lemma exists_lt_of_two_le_card {s : Finset ℝ} (hs : 2 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a < b := by
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨s.min' hs_ne, s.min'_mem hs_ne, s.max' hs_ne, s.max'_mem hs_ne,
    lt_of_le_of_ne (s.min'_le _ (s.max'_mem hs_ne)) fun heq ↦ ?_⟩
  have hsub : s ⊆ {s.min' hs_ne} := fun x hx ↦
    Finset.mem_singleton.mpr (le_antisymm (heq ▸ s.le_max' x hx) (s.min'_le x hx))
  have hle1 : s.card ≤ 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _); omega
/-- Concept class of closed left half-rays $\{x \mapsto \mathbf{1}_{x \le \theta}\}$ on `ℝ`. -/
def closedHalfRayClass : Set (ℝ → Bool) := {h | ∃ θ : ℝ, h = fun x : ℝ ↦ decide (x ≤ θ)}
/-- Definitional expansion of `closedHalfRayClass`. -/
lemma closedHalfRayClass_def : closedHalfRayClass = {h | ∃ θ : ℝ, h = fun x ↦ decide (x ≤ θ)} := rfl
/-- Membership characterization for `closedHalfRayClass`. -/
@[simp, grind =] theorem mem_closedHalfRayClass_iff {h : ℝ → Bool} :
    h ∈ closedHalfRayClass ↔ ∃ θ : ℝ, h = fun x : ℝ ↦ decide (x ≤ θ) := Iff.rfl
/-- `closedHalfRayClass` has exact Vapnik–Chervonenkis dimension $1$ on $\mathbb{R}$. -/
theorem hasVCDim_closedHalfRayClass : HasVCDim closedHalfRayClass 1 := by
  rw [hasVCDim_def]; refine ⟨⟨{0}, Finset.card_singleton 0, ?_⟩, ?_⟩
  · rw [shatters_def]; intro f; let z₀ : ↥(({0} : Finset ℝ) : Set ℝ) := ⟨0, by simp⟩
    refine ⟨fun x ↦ decide (x ≤ if f z₀ then 0 else -1), ⟨_, rfl⟩, fun x ↦ ?_⟩
    rw [show x = z₀ from Subtype.ext (by simpa [z₀] using x.2)]; cases hf : f z₀ <;> norm_num [z₀]
  · rw [hasVCDimLe_def]; intro s hshat; by_contra hgt
    obtain ⟨a, ha, b, hb, hab⟩ := exists_lt_of_two_le_card (by omega : 2 ≤ s.card)
    rw [shatters_def] at hshat; obtain ⟨_, ⟨θ, rfl⟩, hEq⟩ := hshat (fun x ↦ decide ((x : ℝ) = b))
    have h_a := hEq ⟨a, ha⟩; have h_b := hEq ⟨b, hb⟩
    simp only [hab.ne, decide_false, decide_eq_false_iff_not, not_le] at h_a
    simp only [decide_true, decide_eq_true_eq] at h_b; linarith

/-- Concept class of finite-support indicators $\{x \mapsto \mathbf{1}_{x \in S} : |S| \le d\}$. -/
def atMostCardClass (d : ℕ) : Set (ℝ → Bool) :=
  {h | ∃ S : Finset ℝ, S.card ≤ d ∧ h = fun x : ℝ ↦ decide (x ∈ S)}
/-- Definitional expansion of `atMostCardClass`. -/
lemma atMostCardClass_def (d : ℕ) :
    atMostCardClass d = {h | ∃ S : Finset ℝ, S.card ≤ d ∧ h = fun x : ℝ ↦ decide (x ∈ S)} := rfl
/-- Membership characterization for `atMostCardClass`. -/
@[simp, grind =] theorem mem_atMostCardClass_iff {d : ℕ} {h : ℝ → Bool} :
    h ∈ atMostCardClass d ↔ ∃ S : Finset ℝ, S.card ≤ d ∧ h = fun x : ℝ ↦ decide (x ∈ S) := Iff.rfl
/-- Every finite $s \subseteq \mathbb{R}$ with $|s| \le d$ is shattered by `atMostCardClass d`. -/
theorem shatters_atMostCardClass_of_card_le {d : ℕ} {s : Finset ℝ} (hs : s.card ≤ d) :
    Shatters (atMostCardClass d) (s : Set ℝ) := by
  classical
  rw [shatters_def]; intro f
  let S := (s.attach.filter fun x ↦ f ⟨x.1, Finset.mem_coe.mpr x.2⟩ = true).image Subtype.val
  have hS : S.card ≤ d := Finset.card_image_le.trans
    ((Finset.card_filter_le _ _).trans (Finset.card_attach.trans_le hs))
  refine ⟨fun x ↦ decide (x ∈ S), ⟨S, hS, rfl⟩, fun x ↦ Bool.eq_iff_iff.mpr ?_⟩
  simp only [S, decide_eq_true_eq, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
  refine ⟨fun ⟨z, hz, hzx⟩ ↦ ?_, fun hfx ↦ ⟨⟨x.1, Finset.mem_coe.mp x.2⟩, hfx, rfl⟩⟩
  rwa [show (⟨z.1, Finset.mem_coe.mpr z.2⟩ : ↥(s : Set ℝ)) = x from Subtype.ext hzx] at hz
/-- For every $d \in \mathbb{N}$, `atMostCardClass d` has exact VC dimension $d$ on $\mathbb{R}$. -/
theorem hasVCDim_atMostCardClass (d : ℕ) : HasVCDim (atMostCardClass d) d := by
  rw [hasVCDim_def]; let s₀ : Finset ℝ := (Finset.range d).image (fun k : ℕ ↦ (k : ℝ))
  have hs₀ : s₀.card = d :=
    (Finset.card_image_of_injective _ Nat.cast_injective).trans (Finset.card_range d)
  refine ⟨⟨s₀, hs₀, shatters_atMostCardClass_of_card_le hs₀.le⟩, ?_⟩
  rw [hasVCDimLe_def]; intro s hshat; rw [shatters_def] at hshat
  obtain ⟨_, ⟨S, hS_card, rfl⟩, hEq⟩ := hshat (fun _ ↦ true)
  exact (Finset.card_le_card fun x hx ↦ of_decide_eq_true (hEq ⟨x, Finset.mem_coe.mpr hx⟩)).trans
    hS_card

/-- Concrete $(\eta, n)$ simultaneously inhabiting all upper- and lower-bound hypotheses and rates
for any class with `HasVCDim H d` ($d \ge 1$). -/
theorem exists_joint_regime_of_hasVCDim {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hvc : HasVCDim H d) (hd : 1 ≤ d) :
    ∃ (η : ℝ) (n : ℕ), 0 < η ∧ η < 1 / (4 * (d : ℝ)) ∧ η < 1 / (d : ℝ) ∧ 1 / η ≤ (n : ℝ) ∧
      (6 / η) * Real.log (64 / √((d : ℝ) * η)) ≤ (n : ℝ) ∧
      (∀ D : PMF (X × Bool), excessError H D η (vcLearner H d η) n ≤
        36 * √(η * (d : ℝ)) * Real.log (Real.exp 1 / (η * (d : ℝ)))) ∧
      ∀ A : RandomizedLearner X, ∃ D : PMF (X × Bool),
        √((d : ℝ) * η) / 36 ≤ excessError H D η A n := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; let η : ℝ := 1 / (9 * (d : ℝ))
  let n : ℕ := 11000 * d; have hη₀ : 0 < η := by positivity
  have hη4 : η < 1 / (4 * (d : ℝ)) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hη1 : η < 1 / (d : ℝ) := one_div_lt_one_div_of_lt hd_pos (by linarith)
  have hn_cast : (n : ℝ) = 11000 * (d : ℝ) := by dsimp [n]; push_cast; ring
  have hn1 : 1 / η ≤ (n : ℝ) := by
    rw [show 1 / η = 9 * (d : ℝ) by dsimp [η]; field_simp [hd_pos.ne']]; linarith
  have hn2 : (6 / η) * Real.log (64 / √((d : ℝ) * η)) ≤ (n : ℝ) := by
    have hsqrt : √((d : ℝ) * η) = 1 / 3 := by
      rw [show (d : ℝ) * η = 1 / 9 by dsimp [η]; field_simp [hd_pos.ne'],
        ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]; norm_num
    have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 192)
    rw [hsqrt, show (64 : ℝ) / (1 / 3) = 192 by norm_num,
      show 6 / η = 54 * (d : ℝ) by dsimp [η]; field_simp [hd_pos.ne']; ring, hn_cast]; nlinarith
  exact ⟨η, n, hη₀, hη4, hη1, hn1, hn2, fun D ↦ excessError_vcLearner_le hvc hd hη₀ hη4 D hn1,
    fun A ↦ exists_excessError_ge_sqrt_div_36 hvc hd A hη₀ hη1 hn2⟩
/-- **Joint intended-domain non-vacuity witness on $\mathbb{R}$**: for every $d \ge 1$, concrete
$(H, \eta, n)$ satisfy all main-theorem hypotheses and $\Theta(\sqrt{d\eta})$ rate bounds. -/
theorem exists_intended_domain_joint_witness {d : ℕ} (hd : 1 ≤ d) :
    ∃ (H : Set (ℝ → Bool)) (η : ℝ) (n : ℕ), HasVCDim H d ∧ 0 < η ∧ η < 1 / (4 * (d : ℝ)) ∧
      η < 1 / (d : ℝ) ∧ 1 / η ≤ (n : ℝ) ∧
      (6 / η) * Real.log (64 / √((d : ℝ) * η)) ≤ (n : ℝ) ∧
      (∀ D : PMF (ℝ × Bool), excessError H D η (vcLearner H d η) n ≤
        36 * √(η * (d : ℝ)) * Real.log (Real.exp 1 / (η * (d : ℝ)))) ∧
      ∀ A : RandomizedLearner ℝ, ∃ D : PMF (ℝ × Bool),
        √((d : ℝ) * η) / 36 ≤ excessError H D η A n := by
  let H : Set (ℝ → Bool) := if d = 1 then closedHalfRayClass else atMostCardClass d
  have hvc : HasVCDim H d := by
    by_cases hd1 : d = 1
    · subst hd1; simpa [H] using hasVCDim_closedHalfRayClass
    · simpa [H, hd1] using hasVCDim_atMostCardClass d
  obtain ⟨η, n, h1, h2, h3, h4, h5, h6, h7⟩ := exists_joint_regime_of_hasVCDim hvc hd
  exact ⟨H, η, n, hvc, h1, h2, h3, h4, h5, h6, h7⟩

/-! ### 2. Sauer–Shelah Printed Binomial Index Counterexample -/

/-- Any representative set $\mathcal{H}_s$ on a shattered $s$ has $|\mathcal{H}_s| \ge 2^{|s|}$. -/
theorem two_pow_card_le_card_of_shatters {X : Type*} {H : Set (X → Bool)} {s : Finset X}
    {H_s : Finset (X → Bool)} (hshat : Shatters H (s : Set X))
    (hrep : IsRepSetOn H (s : Set X) H_s) : 2 ^ s.card ≤ H_s.card := by
  classical
  rw [shatters_def] at hshat; rw [isRepSetOn_def] at hrep; let Dom : Type _ := ↥(s : Set X)
  have hex (f : Dom → Bool) : ∃ h' ∈ H_s, ∀ x : Dom, h' x.1 = f x := by
    obtain ⟨h, hh, hfh⟩ := hshat f; obtain ⟨h', hh', hagree⟩ := hrep.2.2 h hh
    rw [agreeOn_def] at hagree; exact ⟨h', hh', fun x ↦ (hagree x.1 x.2).symm.trans (hfh x)⟩
  choose φ hφ_mem hφ_eq using hex
  have hinj : Set.InjOn φ (Finset.univ : Finset (Dom → Bool)) := fun f₁ _ f₂ _ hEq ↦ by
    ext x; rw [← hφ_eq f₁ x, hEq, hφ_eq f₂ x]
  simpa [Dom, Fintype.card_coe] using Finset.card_le_card_of_injOn φ (fun f _ ↦ hφ_mem f) hinj
/-- **Real-carrier counterexample to the printed $\binom{n}{d}$ Sauer–Shelah sum**: on $\mathbb{R}$,
`atMostCardClass 2` shatters $s = \{0, 1\}$, so $|\mathcal{H}_s| = 4 > 3 =
\sum_{i=0}^2 \binom{2}{2}$. -/
theorem counterexample_sauer_printed_binomial_index :
    HasVCDim (atMostCardClass 2) 2 ∧ ({0, 1} : Finset ℝ).card = 2 ∧
      IsRepSetOn (atMostCardClass 2) (({0, 1} : Finset ℝ) : Set ℝ)
        (repSetOn (atMostCardClass 2) {0, 1}) ∧
      ¬((repSetOn (atMostCardClass 2) {0, 1}).card ≤
        ∑ _i ∈ Finset.range (2 + 1), ({0, 1} : Finset ℝ).card.choose 2) := by
  have hs : ({0, 1} : Finset ℝ).card = 2 := by norm_num
  have hrep := isRepSetOn_repSetOn (atMostCardClass 2) ({0, 1} : Finset ℝ)
  have hpow := two_pow_card_le_card_of_shatters
    (shatters_atMostCardClass_of_card_le (d := 2) hs.le) hrep
  rw [hs] at hpow; refine ⟨hasVCDim_atMostCardClass 2, hs, hrep, ?_⟩
  rw [hs]; norm_num at hpow ⊢; omega

/-! ### 3. Prediction Stability vs. Adversarial Loss Bounds and Counterexample -/

private lemma sSup_const_image {α : Type*} {s : Set α} (hs : s.Nonempty) (c : ℝ) :
    sSup ((fun _ ↦ c) '' s) = c := by
  have himg := hs.image (fun _ ↦ c); obtain ⟨a₀, ha₀⟩ := hs
  exact le_antisymm (csSup_le himg (by rintro _ ⟨_, _, rfl⟩; exact le_rfl))
    (le_csSup ⟨c, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩ ⟨a₀, ha₀, rfl⟩)
private lemma sSup_seed_ball_nonneg {Z : Type*} {n : ℕ} (η : ℝ) (S : Fin n → Z)
    (g : (Fin n → Z) → ℝ → ℝ) : 0 ≤ sSup ((fun S' ↦ seedExpect (g S')) '' hammingBall η S) :=
  Real.sSup_nonneg (by rintro _ ⟨_, _, rfl⟩; exact seedExpect_nonneg _)
private lemma sSup_seed_ball_le_one {Z : Type*} {n : ℕ} (η : ℝ) (S : Fin n → Z)
    (g : (Fin n → Z) → ℝ → ℝ) (hg : ∀ S' r, g S' r ≤ 1) :
    sSup ((fun S' ↦ seedExpect (g S')) '' hammingBall η S) ≤ 1 :=
  Real.sSup_le (by rintro _ ⟨_, _, rfl⟩; exact seedExpect_le_one fun r _ ↦ hg _ r) zero_le_one
private lemma bddAbove_seed_ball {Z : Type*} {n : ℕ} (η : ℝ) (S : Fin n → Z)
    (g : (Fin n → Z) → ℝ → ℝ) (hg : ∀ S' r, g S' r ≤ 1) :
    BddAbove ((fun S' ↦ seedExpect (g S')) '' hammingBall η S) :=
  ⟨1, by rintro _ ⟨_, _, rfl⟩; exact seedExpect_le_one fun r _ ↦ hg _ r⟩

/-- Sharp general bound $\lambda_n(\mathcal{A} \mid \mathcal{D}, \eta) \le
2 L_{\mathcal{D}, \eta}(\mathcal{A}, n)$ for all $\mathcal{D}$, $\eta \ge 0$, $\mathcal{A}$, $n$. -/
theorem predStability_le_two_mul_advLoss {X : Type*} (D : PMF (X × Bool)) {η : ℝ}
    (hη : 0 ≤ η) (A : RandomizedLearner X) (n : ℕ) :
    predStability A D η n ≤ 2 * advLoss D η A n := by
  let stabPt (S : Fin n → X × Bool) (z : X × Bool) : ℝ :=
    sSup ((fun S' ↦ seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) (A.predict r S z.1))) ''
      hammingBall η S)
  let advPt (S : Fin n → X × Bool) (z : X × Bool) : ℝ :=
    sSup ((fun S' ↦ seedExpect (fun r ↦ labelLoss (A.predict r S' z.1) z.2)) '' hammingBall η S)
  let cleanPt (S : Fin n → X × Bool) (z : X × Bool) :=
    seedExpect (fun r ↦ labelLoss (A.predict r S z.1) z.2)
  have hadv_nn (S) (z) : 0 ≤ advPt S z := sSup_seed_ball_nonneg η S _
  have hadv_le (S) (z) : advPt S z ≤ 1 := sSup_seed_ball_le_one η S _ fun _ _ ↦ labelLoss_le_one _ _
  have hclean_le (S) (z) : cleanPt S z ≤ 1 := seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _
  have hpt (S) (z) : stabPt S z ≤ advPt S z + cleanPt S z := by
    refine csSup_le ((hammingBall_nonempty hη S).image _) ?_; rintro _ ⟨S', hS', rfl⟩
    have htri := seedExpect_mono
      (fun _ _ ↦ add_le_add (labelLoss_le_one (A.predict _ S' z.1) z.2)
        (labelLoss_le_one (A.predict _ S z.1) z.2))
      fun r _ ↦ labelLoss_comm (A.predict r S z.1) z.2 ▸
        labelLoss_triangle (A.predict r S' z.1) z.2 (A.predict r S z.1)
    rw [seedExpect_add (fun _ _ ↦ labelLoss_nonneg _ _) (fun _ _ ↦ labelLoss_nonneg _ _)
      (fun _ _ ↦ labelLoss_le_one _ _) (fun _ _ ↦ labelLoss_le_one _ _)
      (A.measurable_labelLoss_const S' z.1 z.2)] at htri
    exact htri.trans (add_le_add (le_csSup
      (bddAbove_seed_ball η S _ fun _ _ ↦ labelLoss_le_one _ _) ⟨S', hS', rfl⟩) le_rfl)
  have hdecomp : predStability A D η n ≤ advLoss D η A n + learnerLoss D A n := by
    rw [predStability_def, advLoss_def, learnerLoss_def]
    refine (pmfExpect_mono_of_nonneg_le (C := 1 + 1)
      (fun S ↦ pmfExpect_nonneg fun _ ↦ sSup_seed_ball_nonneg η S _)
      (fun S ↦ pmfExpect_le_of_le_const (fun z ↦ add_nonneg (hadv_nn S z) (seedExpect_nonneg _))
        (fun z ↦ add_le_add (hadv_le S z) (hclean_le S z)))
      fun S ↦ pmfExpect_mono_of_nonneg_le (C := 1 + 1) (fun _ ↦ sSup_seed_ball_nonneg η S _)
        (fun z ↦ add_le_add (hadv_le S z) (hclean_le S z)) (hpt S)).trans_eq ?_
    have h_in (S) := pmfExpect_add (D := D) zero_le_one
      (fun z ↦ (abs_of_nonneg (hadv_nn S z)).trans_le (hadv_le S z))
      (fun z ↦ (abs_of_nonneg (seedExpect_nonneg _)).trans_le (hclean_le S z))
    simp only [h_in]; exact pmfExpect_add (D := samplePMF D n) zero_le_one
      (fun S ↦ (abs_of_nonneg (pmfExpect_nonneg (hadv_nn S))).trans_le
        (pmfExpect_le_of_le_const (hadv_nn S) (hadv_le S)))
      (fun S ↦ (abs_of_nonneg (pmfExpect_nonneg fun _ ↦ seedExpect_nonneg _)).trans_le
        (pmfExpect_le_of_le_const (fun _ ↦ seedExpect_nonneg _) (hclean_le S)))
  linarith [learnerLoss_le_advLoss D hη A n]

/-- Unscaled bound $\lambda_n(\mathrm{ofMarginal}\,f \mid \mathcal{D}, \eta) \le
L_{\mathcal{D}, \eta}(\mathrm{ofMarginal}\,f, n)$ for $[0, 1]$-valued threshold-coupled learners. -/
theorem predStability_ofMarginal_le_advLoss {X : Type*} (D : PMF (X × Bool)) {η : ℝ}
    (hη : 0 ≤ η) {f : {n : ℕ} → (Fin n → X × Bool) → X → ℝ}
    (hf : ∀ {n : ℕ} (S : Fin n → X × Bool) (x : X), f S x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    predStability (RandomizedLearner.ofMarginal f) D η n ≤
      advLoss D η (RandomizedLearner.ofMarginal f) n := by
  let B := RandomizedLearner.ofMarginal f
  have hpt (S : Fin n → X × Bool) (z : X × Bool) :
      sSup ((fun S' ↦ seedExpect (fun r ↦ labelLoss (B.predict r S' z.1) (B.predict r S z.1))) ''
        hammingBall η S) ≤ sSup ((fun S' ↦
          seedExpect (fun r ↦ labelLoss (B.predict r S' z.1) z.2)) '' hammingBall η S) := by
    rcases z with ⟨x, y⟩; refine csSup_le ((hammingBall_nonempty hη S).image _) ?_
    rintro _ ⟨S', hS', rfl⟩; dsimp only [B]
    rw [seedExpect_labelLoss_ofMarginal_eq_abs_sub (hf S' x) (hf S x)]
    have hbdd := bddAbove_seed_ball η S (fun T r ↦ labelLoss (B.predict r T x) y)
      fun _ _ ↦ labelLoss_le_one _ _
    have hle_T {T} (hT : T ∈ hammingBall η S) : |f T x - labelToReal y| ≤
        sSup ((fun T ↦ seedExpect (fun r ↦ labelLoss (B.predict r T x) y)) '' hammingBall η S) :=
      ((seedExpect_labelLoss_eq_abs_marginal_sub B T x y).trans
        (by rw [marginal_ofMarginal hf])).symm.trans_le (le_csSup hbdd ⟨T, hT, rfl⟩)
    have h1 := hle_T hS'; have h2 := hle_T (self_mem_hammingBall hη S)
    obtain ⟨ha0, ha1⟩ := hf S' x; obtain ⟨hb0, hb1⟩ := hf S x
    cases y <;> simp only [labelToReal_false, labelToReal_true, sub_zero] at h1 h2
    · rw [abs_of_nonneg ha0] at h1; rw [abs_of_nonneg hb0] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr ha1)] at h1; rw [abs_of_nonpos (sub_nonpos.mpr hb1)] at h2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [predStability_def, advLoss_def]
  exact pmfExpect_mono_of_nonneg_le (C := 1)
    (fun S ↦ pmfExpect_nonneg fun _ ↦ sSup_seed_ball_nonneg η S _)
    (fun S ↦ pmfExpect_le_of_le_const (fun _ ↦ sSup_seed_ball_nonneg η S _)
      fun _ ↦ sSup_seed_ball_le_one η S _ fun _ _ ↦ labelLoss_le_one _ _)
    fun S ↦ pmfExpect_mono_of_nonneg_le (C := 1) (fun _ ↦ sSup_seed_ball_nonneg η S _)
      (fun _ ↦ sSup_seed_ball_le_one η S _ fun _ _ ↦ labelLoss_le_one _ _) (hpt S)

/-- An i.i.d. $n$-sample from `PMF.pure a` is the point mass on `fun _ ↦ a`. -/
@[simp] theorem samplePMF_pure {α : Type*} (a : α) (n : ℕ) :
    samplePMF (PMF.pure a) n = PMF.pure (fun _ : Fin n ↦ a) := by
  ext S; rw [samplePMF_apply, PMF.pure_apply]
  by_cases hS : S = fun _ ↦ a
  · subst hS; simp [PMF.pure_apply]
  · obtain ⟨i, hi⟩ : ∃ i, S i ≠ a := by by_contra h; push Not at h; exact hS (funext h)
    simp only [hS, ↓reduceIte]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Anti-coupled learner on $\mathbb{R}$ using $\mathbf{1}_{r \le 1/2}$ if
$S_0 = (0, \mathrm{false})$ and $\mathbf{1}_{r > 1/2}$ otherwise. -/
def antiCoupledLearner : RandomizedLearner ℝ where
  predict {m} r S _ :=
    if hm : 0 < m then
      if S ⟨0, hm⟩ = ((0 : ℝ), false) then decide (r ≤ 1 / 2) else decide (1 / 2 < r)
    else decide (r ≤ 1 / 2)
  measurable_predict {m} S x := by
    have hle : Measurable (fun r : ℝ ↦ decide (r ≤ 1 / 2)) :=
      (RandomizedLearner.ofMarginal (fun _ _ ↦ (1 / 2 : ℝ))).measurable_predict S x
    have hgt : Measurable (fun r : ℝ ↦ decide ((1 / 2 : ℝ) < r)) := by
      rw [show (fun r : ℝ ↦ decide ((1 / 2 : ℝ) < r)) =
          Bool.not ∘ fun r ↦ decide (r ≤ 1 / 2) by ext r; simp [← not_le]]
      exact (measurable_of_countable Bool.not).comp hle
    by_cases hm : 0 < m
    · by_cases hS : S ⟨0, hm⟩ = ((0 : ℝ), false)
      · simpa [hm, hS] using hle
      · simpa [hm, hS] using hgt
    · simpa [hm] using hle
private lemma antiCoupledLearner_predict_two (r : ℝ) (S : Fin 2 → ℝ × Bool) (x : ℝ) :
    antiCoupledLearner.predict r S x =
      if S 0 = ((0 : ℝ), false) then decide (r ≤ 1 / 2) else decide (1 / 2 < r) := rfl

/-- **Anti-coupled learner counterexample**: on $\mathbb{R}$ with
$\mathcal{D} = \delta_{(0, \mathrm{false})}$, $\eta = 1/2 \in (0, 1)$, and $n = 2$,
`antiCoupledLearner` satisfies $\lambda_2 = 1 > 1/2 = L_{\mathcal{D}, 1/2}$. -/
theorem counterexample_predStability_gt_advLoss :
    let D : PMF (ℝ × Bool) := PMF.pure ((0 : ℝ), false)
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
      predStability antiCoupledLearner D (1 / 2) 2 = 1 ∧
      advLoss D (1 / 2) antiCoupledLearner 2 = 1 / 2 ∧
      advLoss D (1 / 2) antiCoupledLearner 2 < predStability antiCoupledLearner D (1 / 2) 2 := by
  intro D; let S₀ : Fin 2 → ℝ × Bool := fun _ ↦ ((0 : ℝ), false)
  let S₁ : Fin 2 → ℝ × Bool := fun i ↦ if i = 0 then ((0 : ℝ), true) else ((0 : ℝ), false)
  have hfin2_eq1 (i : Fin 2) (hi0 : i ≠ 0) : i = 1 := by ext; omega
  let halfL := RandomizedLearner.ofMarginal
    fun {_k : ℕ} (_ : Fin _k → ℝ × Bool) (_ : ℝ) ↦ (1 / 2 : ℝ)
  have hhalf_pred (r : ℝ) (S' : Fin 2 → ℝ × Bool) : halfL.predict r S' 0 = decide (r ≤ 1 / 2) := rfl
  have hhalf_mem {k : ℕ} (_S : Fin k → ℝ × Bool) (_x : ℝ) : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  have hS₁_ball : S₁ ∈ hammingBall (1 / 2) S₀ := by
    let _ := Classical.propDecidable; rw [mem_hammingBall_iff, normHammingDist_def]
    have hsub : (Finset.univ.filter fun i : Fin 2 ↦ ¬(S₀ i = S₁ i)) ⊆ ({0} : Finset (Fin 2)) := by
      intro i hi; by_cases hi0 : i = 0
      · exact Finset.mem_singleton.mpr hi0
      · have hi1 := hfin2_eq1 i hi0; subst hi1; exact ((Finset.mem_filter.mp hi).2 rfl).elim
    have hcard : ((Finset.univ.filter fun i : Fin 2 ↦ ¬(S₀ i = S₁ i)).card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
    linarith
  have hadv_pt (S' : Fin 2 → ℝ × Bool) :
      seedExpect (fun r ↦ labelLoss (antiCoupledLearner.predict r S' 0) false) = 1 / 2 := by
    by_cases hS' : S' 0 = ((0 : ℝ), false)
    · rw [show (fun r ↦ labelLoss (antiCoupledLearner.predict r S' 0) false) = fun r ↦
          labelLoss (halfL.predict r S' 0) false by ext r; simp [antiCoupledLearner_predict_two,
            hS', hhalf_pred], seedExpect_labelLoss_eq_abs_marginal_sub,
        marginal_ofMarginal hhalf_mem]; norm_num
    · rw [show (fun r ↦ labelLoss (antiCoupledLearner.predict r S' 0) false) =
          fun r ↦ labelLoss (halfL.predict r S' 0) true by
        ext r; simp only [antiCoupledLearner_predict_two, hS', ↓reduceIte, ← not_le, decide_not,
          hhalf_pred]; cases decide (r ≤ 1 / 2) <;> simp [labelLoss_eq_ite],
        seedExpect_labelLoss_eq_abs_marginal_sub, marginal_ofMarginal hhalf_mem]; norm_num
  have hadv_eq : advLoss D (1 / 2) antiCoupledLearner 2 = 1 / 2 := by
    rw [advLoss_def]; dsimp only [D]; rw [samplePMF_pure, pmfExpect_pure, pmfExpect_pure]
    simp_rw [hadv_pt]; exact sSup_const_image (hammingBall_nonempty (by norm_num) S₀) (1 / 2)
  have hstab_eq : predStability antiCoupledLearner D (1 / 2) 2 = 1 := by
    refine le_antisymm (predStability_le_one antiCoupledLearner D (1 / 2) 2) ?_
    rw [predStability_def]; dsimp only [D]; rw [samplePMF_pure, pmfExpect_pure, pmfExpect_pure]
    have hS₁0 : S₁ 0 ≠ ((0 : ℝ), false) := by simp [S₁]
    have hS₀0 : S₀ 0 = ((0 : ℝ), false) := rfl
    have hdis : seedExpect (fun r ↦ labelLoss (antiCoupledLearner.predict r S₁ 0)
        (antiCoupledLearner.predict r S₀ 0)) = 1 := by
      rw [show (fun r ↦ labelLoss (antiCoupledLearner.predict r S₁ 0)
          (antiCoupledLearner.predict r S₀ 0)) = fun _ ↦ (1 : ℝ) by
        ext r; simp only [antiCoupledLearner_predict_two, hS₁0, hS₀0, ↓reduceIte, ← not_le,
          decide_not]; cases decide (r ≤ 1 / 2) <;> simp [labelLoss_eq_ite],
        seedExpect_const zero_le_one]
    exact hdis.symm.le.trans (le_csSup
      (bddAbove_seed_ball (1 / 2) S₀ _ fun _ _ ↦ labelLoss_le_one _ _) ⟨S₁, hS₁_ball, rfl⟩)
  exact ⟨by norm_num, by norm_num, hstab_eq, hadv_eq, by linarith⟩

/-! ### 4. Oblivious Excess Error vs. Functional Oblivious Excess Counterexample -/

/-- Canonical two-point embedding $\mathrm{Fin}\,2 \hookrightarrow \mathbb{R}$ ($0 \mapsto 0$,
$1 \mapsto 1$). -/
def twoPointEmb : Fin 2 ↪ ℝ := ⟨fun i ↦ (i.1 : ℝ), fun _ _ h ↦ Fin.ext (Nat.cast_injective h)⟩
/-- Coordinate evaluation of `twoPointEmb`. -/
@[simp, grind =] theorem twoPointEmb_apply (i : Fin 2) : twoPointEmb i = (i.1 : ℝ) := rfl
/-- `atMostCardClass 2` shatters `Set.range twoPointEmb`. -/
theorem shatters_atMostCardClass_range_twoPointEmb :
    Shatters (atMostCardClass 2) (Set.range twoPointEmb) := by
  rw [show Set.range twoPointEmb = ↑(Finset.univ.map twoPointEmb) by simp]
  exact shatters_atMostCardClass_of_card_le (by simp)

/-- Deterministic learner on $\mathbb{R}$ predicting `false` on a $2$-sample when both sampled
features equal $0$, and `true` otherwise. -/
def featureDetectorLearner : RandomizedLearner ℝ :=
  RandomizedLearner.ofDeterministic fun {m} S _ ↦
    if hm : m = 2 then !(decide ((S ⟨0, by omega⟩).1 = 0 ∧ (S ⟨1, by omega⟩).1 = 0)) else true
private lemma pmfExpect_samplePMF_two {α : Type*} (D : PMF α) {g : (Fin 2 → α) → ℝ}
    (hg_bdd : ∀ S, |g S| ≤ 1) :
    pmfExpect (samplePMF D 2) g =
      pmfExpect D (fun z₀ ↦ pmfExpect D (fun z₁ ↦ g (Fin.cons z₀ (Fin.cons z₁ Fin.elim0)))) := by
  rw [samplePMF_succ, pmfExpect_bind D _ zero_le_one hg_bdd]; congr 1; ext z₀
  rw [pmfExpect_map (samplePMF D 1) _ zero_le_one hg_bdd, samplePMF_succ,
    pmfExpect_bind D _ (f := g ∘ Fin.cons z₀) zero_le_one (fun S₁ ↦ hg_bdd (Fin.cons z₀ S₁))]
  congr 1; ext z₁
  rw [samplePMF_zero, pmfExpect_map (PMF.pure Fin.elim0) _ (f := g ∘ Fin.cons z₀)
    zero_le_one (fun S₁ ↦ hg_bdd (Fin.cons z₀ S₁)), pmfExpect_pure]; rfl

/-- Under any $2$-coin distribution $\mathcal{D}_{u'}$, `featureDetectorLearner` has constant bias
$1/4$ at every coordinate $i \in \mathrm{Fin}\,2$. -/
theorem learnerBiasMap_featureDetectorLearner (hd : 1 ≤ 2) (u' : Fin 2 → ℝ) (i : Fin 2) :
    learnerBiasMap hd twoPointEmb featureDetectorLearner 2 u' i = 1 / 4 := by
  let D' := coinPMF hd twoPointEmb u'; let ind0 (z : ℝ × Bool) : ℝ := if z.1 = 0 then 1 else 0
  have hind0_bdd (z) : |ind0 z| ≤ 1 := by dsimp [ind0]; split_ifs <;> norm_num
  have hind0_exp : pmfExpect D' ind0 = 1 / 2 := by
    rw [pmfExpect_coinPMF_clamp hd twoPointEmb u' zero_le_one hind0_bdd, Fin.sum_univ_two]
    dsimp [ind0]; norm_num
  have hmarg (S : Fin 2 → ℝ × Bool) :
      featureDetectorLearner.marginal S (twoPointEmb i) = 1 - ind0 (S 0) * ind0 (S 1) := by
    rw [RandomizedLearner.marginal_def, show (fun r ↦
      labelToReal (featureDetectorLearner.predict r S (twoPointEmb i))) =
      fun _ ↦ labelToReal (!(decide ((S 0).1 = 0 ∧ (S 1).1 = 0))) from rfl,
      seedExpect_const (labelToReal_nonneg _)]
    by_cases h0 : (S 0).1 = 0 <;> by_cases h1 : (S 1).1 = 0 <;> simp [ind0, h0, h1]
  rw [learnerBiasMap_def]; simp_rw [hmarg]
  rw [pmfExpect_samplePMF_two D' (fun _ ↦ by dsimp [ind0]; split_ifs <;> norm_num)]
  have h_in (z₀ : ℝ × Bool) :
      pmfExpect D' (fun z₁ ↦ 1 - ind0 z₀ * ind0 z₁) = 1 - ind0 z₀ * (1 / 2) := by
    rw [pmfExpect_sub (D := D') zero_le_one (fun _ ↦ by norm_num)
      (fun _ ↦ by dsimp [ind0]; split_ifs <;> norm_num),
      pmfExpect_const, pmfExpect_const_mul, hind0_exp]
  simp only [Fin.cons_zero, Fin.cons_one, h_in]
  rw [pmfExpect_sub (D := D') zero_le_one (fun _ ↦ by norm_num)
    (fun _ ↦ by dsimp [ind0]; split_ifs <;> norm_num),
    pmfExpect_const, pmfExpect_mul_const, hind0_exp]; norm_num

/-- **Counterexample to equality between distributional and functional oblivious excess**: on
$\mathbb{R}$ with `atMostCardClass 2`, `twoPointEmb`, $u = (1/2, 1/2) \in I^2$, $\eta = 1/2$, and
$n = 2$, `featureDetectorLearner` has functional oblivious excess $1/4 < 1 =
\mathtt{excess}_{\mathcal{H}, \mathcal{D}_u, 1/2}^{\mathtt{obl}}(\mathcal{A}, 2)$. -/
theorem counterexample_oblExcessError_gt_funcOblExcess :
    let hd : 1 ≤ 2 := by decide
    let u : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let D_u : PMF (ℝ × Bool) := coinPMF hd twoPointEmb u
    HasVCDim (atMostCardClass 2) 2 ∧ Shatters (atMostCardClass 2) (Set.range twoPointEmb) ∧
      u ∈ BiasCube 2 ∧
      funcOblExcess u (1 / 2) (learnerBiasMap hd twoPointEmb featureDetectorLearner 2) = 1 / 4 ∧
      oblExcessError (atMostCardClass 2) D_u (1 / 2) featureDetectorLearner 2 = 1 ∧
      funcOblExcess u (1 / 2) (learnerBiasMap hd twoPointEmb featureDetectorLearner 2) <
        oblExcessError (atMostCardClass 2) D_u (1 / 2) featureDetectorLearner 2 := by
  intro hd u D_u; have hshat := shatters_atMostCardClass_range_twoPointEmb
  have hu : u ∈ BiasCube 2 := fun _ ↦ by rw [mem_biasInterval_iff]; dsimp [u]; norm_num
  let F := learnerBiasMap hd twoPointEmb featureDetectorLearner 2
  have hfunc : funcOblExcess u (1 / 2) F = 1 / 4 := by
    rw [funcOblExcess_def, funcOblLoss_def]
    have hne := biasCubeBall_nonempty (η := 1 / 2) (by norm_num) hu
    have hterm (i : Fin 2) :
        sSup ((fun u' ↦ (1 / 2 + u i) * (1 / 2 - F u' i)) '' biasCubeBall (1 / 2) u) +
        sSup ((fun u' ↦ (1 / 2 - u i) * (1 / 2 + F u' i)) '' biasCubeBall (1 / 2) u) = 1 / 4 := by
      dsimp only [F]; simp_rw [learnerBiasMap_featureDetectorLearner hd _ i]; dsimp only [u]
      norm_num; linarith [sSup_const_image hne (1 / 4), sSup_const_image hne 0]
    simp_rw [hterm]; rw [Fin.sum_univ_two, Fin.sum_univ_two]; dsimp [u]; norm_num
  have hobl : oblExcessError (atMostCardClass 2) D_u (1 / 2) featureDetectorLearner 2 = 1 := by
    rw [oblExcessError_def, show optLoss (atMostCardClass 2) D_u = 0 by
      rw [optLoss_coinPMF_eq hd twoPointEmb hshat hu, Fin.sum_univ_two]; dsimp [u]; norm_num,
      sub_zero]
    refine le_antisymm (oblAdvLoss_le_one D_u (1 / 2) featureDetectorLearner 2) ?_
    let D' : PMF (ℝ × Bool) := PMF.pure ((0 : ℝ), true)
    have hD'_ball : D' ∈ pmfBall (1 / 2) D_u := by
      let _ := Classical.propDecidable; let C := D_u.map fun z ↦ (z, ((0 : ℝ), true))
      have hC : IsPMFCoupling D_u D' C := by
        rw [isPMFCoupling_def]; exact ⟨by dsimp [C]; rw [PMF.map_comp]; exact PMF.map_id D_u,
          by dsimp [C, D']; rw [PMF.map_comp]; exact PMF.map_const D_u ((0 : ℝ), true)⟩
      have hdis : couplingDisagree C = 1 / 2 := by
        rw [couplingDisagree_def, pmfExpect_map D_u (fun z ↦ (z, ((0 : ℝ), true))) zero_le_one
          (fun _ ↦ by split_ifs <;> norm_num)]
        change pmfExpect D_u (fun z ↦ if ¬(z = ((0 : ℝ), true)) then (1 : ℝ) else 0) = 1 / 2
        rw [pmfExpect_coinPMF hd twoPointEmb hu zero_le_one (fun _ ↦ by split_ifs <;> norm_num),
          Fin.sum_univ_two]; dsimp [u]; norm_num
      exact mem_pmfBall_iff.mpr ((pmfDist_le_of_isPMFCoupling hC).trans_eq hdis)
    let g (z : ℝ × Bool) : ℝ := sSup ((fun Q : PMF (ℝ × Bool) ↦ pmfExpect (samplePMF Q 2) fun S' ↦
      seedExpect fun r ↦ labelLoss (featureDetectorLearner.predict r S' z.1) z.2) ''
        pmfBall (1 / 2) D_u)
    have hQbdd (Q : PMF (ℝ × Bool)) (z : ℝ × Bool) : pmfExpect (samplePMF Q 2) (fun S' ↦
        seedExpect fun r ↦ labelLoss (featureDetectorLearner.predict r S' z.1) z.2) ≤ 1 :=
      pmfExpect_le_of_le_const (fun _ ↦ seedExpect_nonneg _)
        fun _ ↦ seedExpect_le_one fun _ _ ↦ labelLoss_le_one _ _
    have hg_bdd (z) : |g z| ≤ 1 := by
      rw [abs_of_nonneg (Real.sSup_nonneg (by
        rintro _ ⟨_, _, rfl⟩; exact pmfExpect_nonneg fun _ ↦ seedExpect_nonneg _))]
      exact Real.sSup_le (by rintro _ ⟨Q, _, rfl⟩; exact hQbdd Q z) zero_le_one
    have hg_true (x₀ : ℝ) : 1 ≤ g (x₀, true) := by
      have hD'_val : pmfExpect (samplePMF D' 2) (fun S' ↦
          seedExpect fun r ↦ labelLoss (featureDetectorLearner.predict r S' x₀) true) = 1 := by
        dsimp only [D']; rw [samplePMF_pure, pmfExpect_pure]
        have hp (r) : featureDetectorLearner.predict r (fun _ : Fin 2 ↦ ((0 : ℝ), true)) x₀ =
          !(decide ((0 : ℝ) = 0 ∧ (0 : ℝ) = 0)) := rfl
        simp_rw [hp]; simp [labelLoss_eq_ite]
      exact hD'_val.symm.le.trans
        (le_csSup ⟨1, by rintro _ ⟨Q, _, rfl⟩; exact hQbdd Q (x₀, true)⟩ ⟨D', hD'_ball, rfl⟩)
    rw [oblAdvLoss_def]; change 1 ≤ pmfExpect D_u g; dsimp only [D_u]
    rw [pmfExpect_coinPMF hd twoPointEmb hu zero_le_one hg_bdd, Fin.sum_univ_two]; dsimp only [u]
    linarith [hg_true (twoPointEmb 0), hg_true (twoPointEmb 1)]
  exact ⟨hasVCDim_atMostCardClass 2, hshat, hu, hfunc, hobl, by dsimp [F] at hfunc; linarith⟩
/-! ### 5. Duplicated Optimal-Loss Term Counterexample on $\mathbb{R}$ -/
/-- Binary concept class of constant predictors $\{\mathbf{0}, \mathbf{1}\}$ on $\mathbb{R}$. -/
def constClass : Set (ℝ → Bool) := {fun _ ↦ false, fun _ ↦ true}
/-- Definitional expansion of `constClass`. -/
lemma constClass_def : constClass = {fun _ ↦ false, fun _ ↦ true} := rfl
/-- Membership characterization for `constClass`. -/
@[simp, grind =] theorem mem_constClass_iff {h : ℝ → Bool} :
    h ∈ constClass ↔ h = (fun _ ↦ false) ∨ h = (fun _ ↦ true) := Iff.rfl
/-- `constClass` has exact Vapnik–Chervonenkis dimension $1$ on $\mathbb{R}$. -/
theorem hasVCDim_constClass : HasVCDim constClass 1 := by
  rw [hasVCDim_def]; refine ⟨⟨{0}, Finset.card_singleton 0, ?_⟩, ?_⟩
  · rw [shatters_def]; intro f; let z₀ : ↥(({0} : Finset ℝ) : Set ℝ) := ⟨0, by simp⟩
    refine ⟨fun _ ↦ f z₀, by cases f z₀ <;> simp, fun x ↦ ?_⟩
    rw [show x = z₀ from Subtype.ext (by simpa [z₀] using x.2)]
  · rw [hasVCDimLe_def]; intro s hshat; by_contra hgt
    obtain ⟨a, ha, b, hb, hab⟩ := exists_lt_of_two_le_card (by omega : 2 ≤ s.card)
    rw [shatters_def] at hshat; obtain ⟨h, hh, hEq⟩ := hshat (fun x ↦ decide ((x : ℝ) = b))
    have h_a := hEq ⟨a, ha⟩; have h_b := hEq ⟨b, hb⟩
    rcases mem_constClass_iff.mp hh with rfl | rfl
    · simp at h_b
    · simp [hab.ne] at h_a
private def rampMarginal {k : ℕ} (S : Fin k → ℝ × Bool) (_x : ℝ) : ℝ :=
  max 0 (min 1 (5 * (1 - sampleLoss S (fun _ ↦ true)) - 2))
private lemma rampMarginal_mem_Icc {k : ℕ} (S : Fin k → ℝ × Bool) (x : ℝ) :
    rampMarginal S x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
/-- Threshold-coupled $5$-Lipschitz ramp learner mapping $\bar{y}_S = 1 - L_S(\mathbf{1})$ to
$\max(0, \min(1, 5 \bar{y}_S - 2))$. -/
def rampLearner : RandomizedLearner ℝ :=
  RandomizedLearner.ofMarginal fun S _ ↦ max 0 (min 1 (5 * (1 - sampleLoss S (fun _ ↦ true)) - 2))

private lemma abs_clamp01_sub_le (a b : ℝ) : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  have hmin : |min 1 a - min 1 b| ≤ |a - b| := by
    rcases le_total 1 a with ha | ha <;> rcases le_total 1 b with hb | hb <;>
      simp only [min_eq_left, min_eq_right, ha, hb] <;>
      exact abs_le.mpr ⟨by linarith [le_abs_self (a - b), neg_le_abs (a - b)],
        by linarith [le_abs_self (a - b), neg_le_abs (a - b)]⟩
  set x := min 1 a; set y := min 1 b; refine (?_ : |max 0 x - max 0 y| ≤ |x - y|).trans hmin
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    simp only [max_eq_left, max_eq_right, hx, hy] <;>
    exact abs_le.mpr ⟨by linarith [le_abs_self (x - y), neg_le_abs (x - y)],
      by linarith [le_abs_self (x - y), neg_le_abs (x - y)]⟩
private lemma popLoss_const_eq (D : PMF (ℝ × Bool)) :
    popLoss D (fun _ ↦ false) = pmfExpect D (fun z ↦ labelToReal z.2) ∧
      pmfExpect D (fun z ↦ 1 - labelToReal z.2) = 1 - popLoss D (fun _ ↦ false) ∧
      popLoss D (fun _ ↦ true) = 1 - popLoss D (fun _ ↦ false) ∧
      optLoss constClass D = min (popLoss D (fun _ ↦ false)) (1 - popLoss D (fun _ ↦ false)) := by
  have hfalse : popLoss D (fun _ ↦ false) = pmfExpect D (fun z ↦ labelToReal z.2) := by
    rw [popLoss_def]; congr 1; ext z; rw [labelLoss_comm, labelLoss_false_right]
  have h1p : pmfExpect D (fun z ↦ 1 - labelToReal z.2) = 1 - popLoss D (fun _ ↦ false) := by
    rw [hfalse, pmfExpect_sub (D := D) zero_le_one (fun _ ↦ by norm_num)
      (fun z ↦ (abs_of_nonneg (labelToReal_nonneg z.2)).trans_le (labelToReal_le_one z.2)),
      pmfExpect_const]
  have htrue : popLoss D (fun _ ↦ true) = 1 - popLoss D (fun _ ↦ false) := by
    rw [popLoss_def, show (fun z : ℝ × Bool ↦ labelLoss true z.2) = fun z ↦ 1 - labelToReal z.2 by
      ext z; rw [labelLoss_comm, labelLoss_true_right], h1p]
  refine ⟨hfalse, h1p, htrue, le_antisymm
    (le_min (optLoss_le_popLoss D (Or.inl rfl)) (htrue ▸ optLoss_le_popLoss D (Or.inr rfl))) ?_⟩
  rw [le_optLoss_iff ⟨fun _ ↦ false, Or.inl rfl⟩]; rintro h (rfl | rfl)
  · exact min_le_left _ _
  · rw [htrue]; exact min_le_right _ _
private lemma pmfExpect_abs_sub_labelToReal (D : PMF (ℝ × Bool)) {c : ℝ} (hc : c ∈ Set.Icc 0 1) :
    pmfExpect D (fun z ↦ |c - labelToReal z.2|) =
      c * (1 - popLoss D (fun _ ↦ false)) + (1 - c) * popLoss D (fun _ ↦ false) := by
  obtain ⟨hp_exp, h1p_exp, _, _⟩ := popLoss_const_eq D
  rw [show (fun z : ℝ × Bool ↦ |c - labelToReal z.2|) =
      fun z ↦ c * (1 - labelToReal z.2) + (1 - c) * labelToReal z.2 by
    ext ⟨_, y⟩; cases y with
    | false => rw [labelToReal_false, sub_zero, abs_of_nonneg hc.1]; ring
    | true => rw [labelToReal_true, abs_of_nonpos (sub_nonpos.mpr hc.2)]; ring,
    pmfExpect_add (D := D) zero_le_one
      (fun z ↦ by have h0 := labelToReal_nonneg z.2; have h1 := labelToReal_le_one z.2
                  rw [abs_of_nonneg (by nlinarith [hc.1])]; nlinarith [hc.1, hc.2])
      (fun z ↦ by have h0 := labelToReal_nonneg z.2; have h1 := labelToReal_le_one z.2
                  rw [abs_of_nonneg (by nlinarith [hc.2])]; nlinarith [hc.1, hc.2]),
    pmfExpect_const_mul, pmfExpect_const_mul, h1p_exp, ← hp_exp]
private lemma variance_empPosRate_le (D : PMF (ℝ × Bool)) {m : ℕ} (hm : 0 < m) :
    pmfExpect (samplePMF D m)
      (fun S ↦ ((1 - sampleLoss S (fun _ ↦ true)) - popLoss D (fun _ ↦ false)) ^ 2) ≤
      1 / (m : ℝ) := by
  let q := popLoss D (fun _ ↦ true); let f (z : ℝ × Bool) : ℝ := labelLoss true z.2 - q
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hq_mem := popLoss_mem_Icc D (fun _ ↦ true)
  have hf_bdd (z : ℝ × Bool) : |f z| ≤ 1 := by
    have hl := labelLoss_mem_Icc true z.2
    exact abs_le.mpr ⟨by dsimp [f]; linarith [hl.1, hq_mem.2],
      by dsimp [f]; linarith [hl.2, hq_mem.1]⟩
  have hsum_bdd {l : ℕ} (T : Fin l → ℝ × Bool) : |∑ i : Fin l, f (T i)| ≤ (l : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hf_bdd (T i)).trans_eq (by simp))
  have hmean (k : ℕ) : pmfExpect (samplePMF D k) (fun S ↦ ∑ i : Fin k, f (S i)) = 0 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have heq (S : Fin k → ℝ × Bool) :
          (∑ i, f (S i)) = (k : ℝ) * (sampleLoss S (fun _ ↦ true) - q) := by
        dsimp [f]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, sampleLoss_def]; field_simp [hk_ne]
      simp_rw [heq]; rw [pmfExpect_const_mul, pmfExpect_sub (D := samplePMF D k) zero_le_one
        (fun S ↦ (abs_of_nonneg (sampleLoss_nonneg S _)).trans_le (sampleLoss_le_one S _))
        (fun _ ↦ (abs_of_nonneg hq_mem.1).trans_le hq_mem.2),
        pmfExpect_sampleLoss_eq_popLoss hk, pmfExpect_const, sub_self, mul_zero]
  have hind (k : ℕ) : pmfExpect (samplePMF D k) (fun S ↦ (∑ i : Fin k, f (S i)) ^ 2) ≤ (k : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      let G (S' : Fin k → ℝ × Bool) : ℝ := ∑ i : Fin k, f (S' i)
      have hsq_bdd {l : ℕ} (T : Fin l → ℝ × Bool) : |(∑ i : Fin l, f (T i)) ^ 2| ≤ (l : ℝ) ^ 2 :=
        (abs_pow _ 2).trans_le (pow_le_pow_left₀ (abs_nonneg _) (hsum_bdd T) 2)
      rw [samplePMF_succ, pmfExpect_bind D _ (by positivity) (fun S ↦ hsq_bdd S)]
      refine pmfExpect_le_of_le_const (fun _ ↦ pmfExpect_nonneg fun _ ↦ sq_nonneg _) fun z₀ ↦ ?_
      rw [pmfExpect_map (samplePMF D k) _ (by positivity) (fun S ↦ hsq_bdd S),
        show ((fun S : Fin (k + 1) → ℝ × Bool ↦ (∑ i, f (S i)) ^ 2) ∘ Fin.cons z₀) =
          fun S' ↦ (f z₀ ^ 2 + 2 * f z₀ * G S') + G S' ^ 2 by
            ext S'; simp only [Function.comp_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
            dsimp [G]; ring]
      let M : ℝ := ((k : ℝ) + 1) ^ 2 + 1
      have hfz_sq : f z₀ ^ 2 ≤ 1 := by
        have h := sq_le_sq.mpr ((hf_bdd z₀).trans_eq abs_one.symm); simpa using h
      have hlin_bdd (S') : |2 * f z₀ * G S'| ≤ 2 * (k : ℝ) := by
        rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
        nlinarith [hf_bdd z₀, hsum_bdd S', abs_nonneg (f z₀), abs_nonneg (G S')]
      rw [pmfExpect_add (D := samplePMF D k) (C := M) (by positivity)
        (fun S' ↦ (abs_add_le _ _).trans (by
          rw [abs_of_nonneg (sq_nonneg _)]; dsimp [M]; nlinarith [hlin_bdd S']))
        (fun S' ↦ (hsq_bdd S').trans (by dsimp [M]; nlinarith)),
        pmfExpect_add (D := samplePMF D k) (C := M) (by positivity)
        (fun _ ↦ by rw [abs_of_nonneg (sq_nonneg _)]; dsimp [M]; nlinarith)
        (fun S' ↦ (hlin_bdd S').trans (by dsimp [M]; nlinarith)),
        pmfExpect_const, pmfExpect_const_mul, hmean k, mul_zero, add_zero]; push_cast; linarith
  have htrue := (popLoss_const_eq D).2.2.1
  have hpt (S : Fin m → ℝ × Bool) :
      ((1 - sampleLoss S (fun _ ↦ true)) - popLoss D (fun _ ↦ false)) ^ 2 =
        (m : ℝ)⁻¹ ^ 2 * (∑ i : Fin m, f (S i)) ^ 2 := by
    have hsum : (∑ i : Fin m, f (S i)) = (∑ i : Fin m, labelLoss true (S i).2) - (m : ℝ) * q := by
      dsimp [f]; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    have hdiff : (1 - sampleLoss S (fun _ ↦ true)) - popLoss D (fun _ ↦ false) =
        -(m : ℝ)⁻¹ * ∑ i : Fin m, f (S i) := by
      dsimp [q] at hsum ⊢; rw [sampleLoss_def, hsum, htrue]; field_simp [hm_pos.ne']; ring
    rw [hdiff]; ring
  simp_rw [hpt]; rw [pmfExpect_const_mul]
  exact (mul_le_mul_of_nonneg_left (hind m) (sq_nonneg _)).trans_eq (by field_simp [hm_pos.ne'])
private lemma advLoss_rampLearner_tail_le (D : PMF (ℝ × Bool)) {m : ℕ} (hm : 0 < m)
    {c : ℝ} (hc : c ∈ Set.Icc 0 1) (hflat : ∀ S : Fin m → ℝ × Bool,
      |(1 - sampleLoss S (fun _ ↦ true)) - popLoss D (fun _ ↦ false)| < 1 / 25 →
      ∀ S' ∈ hammingBall (1 / 100) S, rampMarginal S' 0 = c) :
    advLoss D (1 / 100) rampLearner m ≤ c * (1 - popLoss D (fun _ ↦ false)) +
      (1 - c) * popLoss D (fun _ ↦ false) + 625 / (m : ℝ) := by
  let p := popLoss D (fun _ ↦ false)
  let barY (S : Fin m → ℝ × Bool) := 1 - sampleLoss S (fun _ ↦ true)
  have hramp_eq : rampLearner = RandomizedLearner.ofMarginal rampMarginal := rfl
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := popLoss_mem_Icc D (fun _ ↦ false)
  let q_loss := pmfExpect D (fun z ↦ |c - labelToReal z.2|)
  have hq_nn : 0 ≤ q_loss := pmfExpect_nonneg fun _ ↦ abs_nonneg _
  have hc_bdd (z : ℝ × Bool) : |c - labelToReal z.2| ≤ 1 := by
    have hy := labelToReal_mem_Icc z.2
    exact abs_le.mpr ⟨by linarith [hc.1, hy.2], by linarith [hc.2, hy.1]⟩
  have hvar_bdd (S : Fin m → ℝ × Bool) : |625 * (barY S - p) ^ 2| ≤ 625 := by
    have hb := sampleLoss_mem_Icc S (fun _ ↦ true)
    have hdiff : |barY S - p| ≤ 1 := abs_le.mpr
      ⟨by dsimp [barY]; linarith [hb.2, hp_mem.2], by dsimp [barY]; linarith [hb.1, hp_mem.1]⟩
    have hsq : (barY S - p) ^ 2 ≤ 1 := by
      have h := sq_le_sq.mpr (hdiff.trans_eq abs_one.symm); simpa using h
    rw [abs_of_nonneg (by positivity)]; linarith
  have hS_bound (S : Fin m → ℝ × Bool) : pmfExpect D (fun z ↦ sSup ((fun S' ↦ seedExpect fun r ↦
      labelLoss (rampLearner.predict r S' z.1) z.2) '' hammingBall (1 / 100) S)) ≤
      q_loss + 625 * (barY S - p) ^ 2 := by
    by_cases hlt : |barY S - p| < 1 / 25
    · have hz_le (z : ℝ × Bool) : sSup ((fun S' ↦ seedExpect fun r ↦
          labelLoss (rampLearner.predict r S' z.1) z.2) '' hammingBall (1 / 100) S) ≤
          |c - labelToReal z.2| := by
        refine csSup_le ((hammingBall_nonempty (by norm_num) S).image _) ?_
        rintro _ ⟨S', hS', rfl⟩; dsimp only; rw [hramp_eq, seedExpect_labelLoss_eq_abs_marginal_sub,
          marginal_ofMarginal rampMarginal_mem_Icc,
          show rampMarginal S' z.1 = rampMarginal S' 0 from rfl, hflat S hlt S' hS']
      linarith [pmfExpect_mono_of_nonneg_le (D := D) (C := 1)
        (fun _ ↦ sSup_seed_ball_nonneg _ S _) hc_bdd hz_le, sq_nonneg (barY S - p)]
    · have hsq := pow_le_pow_left₀ (by norm_num) (le_of_not_gt hlt) 2; rw [sq_abs] at hsq
      have hexp1 : pmfExpect D (fun z ↦ sSup ((fun S' ↦ seedExpect fun r ↦
          labelLoss (rampLearner.predict r S' z.1) z.2) '' hammingBall (1 / 100) S)) ≤ 1 :=
        pmfExpect_le_of_le_const (fun _ ↦ sSup_seed_ball_nonneg _ S _)
          fun _ ↦ sSup_seed_ball_le_one (1 / 100) S _ fun _ _ ↦ labelLoss_le_one _ _
      linarith
  rw [advLoss_def]; have hq_le := pmfExpect_le_of_le_const (D := D) (fun _ ↦ abs_nonneg _) hc_bdd
  refine (pmfExpect_mono_of_nonneg_le (C := 1 + 625)
    (fun S ↦ pmfExpect_nonneg fun _ ↦ sSup_seed_ball_nonneg _ S _)
    (fun S ↦ add_le_add hq_le ((le_abs_self _).trans (hvar_bdd S))) hS_bound).trans ?_
  rw [pmfExpect_add (D := samplePMF D m) (C := 625) (by norm_num)
    (fun _ ↦ (abs_of_nonneg hq_nn).trans_le (by linarith)) hvar_bdd, pmfExpect_const,
    pmfExpect_const_mul, show q_loss = c * (1 - p) + (1 - c) * p from
      pmfExpect_abs_sub_labelToReal D hc]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left (variance_empPosRate_le D hm)
    (by norm_num : (0 : ℝ) ≤ 625)).trans_eq (by ring))
/-- **Universal counterexample to the duplicated `optLoss` summand in the VC lower bound**: on
$\mathbb{R}$, `constClass` has VC dimension $d = 1$, $\eta = 1/100 \in (0, 1/d)$, and $n = 10^6 \ge
\frac{6}{\eta}\log\frac{64}{\sqrt{d\eta}}$, yet `rampLearner` violates both printed inequalities
simultaneously for **every** distribution $\mathcal{D}$. -/
theorem counterexample_lower_bound_duplicated_optLoss :
    let η : ℝ := 1 / 100; let n : ℕ := 1000000
    HasVCDim constClass 1 ∧ 0 < η ∧ η < 1 / (1 : ℝ) ∧
      (6 / η) * Real.log (64 / √((1 : ℝ) * η)) ≤ (n : ℝ) ∧
      ∀ D : PMF (ℝ × Bool),
        excessError constClass D η rampLearner n < optLoss constClass D + √((1 : ℝ) * η) / 36 ∧
        excessError constClass D η rampLearner n <
          optLoss constClass D + √((1 : ℝ) * η) / (16 * √2) - Real.exp (-η * (n : ℝ) / 6) := by
  intro η n; have hn_pos : 0 < n := by dsimp [n]; norm_num
  have hn_real : (n : ℝ) = 1000000 := by norm_num [n]
  have hsqrt_η : √((1 : ℝ) * η) = 1 / 10 := by
    dsimp [η]; rw [one_mul, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 10)]; norm_num
  have hn_thresh : (6 / η) * Real.log (64 / √((1 : ℝ) * η)) ≤ (n : ℝ) := by
    rw [hsqrt_η, hn_real]; dsimp [η]; rw [show (64 : ℝ) / (1 / 10) = 640 by norm_num]
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 640)]
  have hrhs_cmp : (1 : ℝ) / 360 ≤ √((1 : ℝ) * η) / (16 * √2) - Real.exp (-η * (n : ℝ) / 6) := by
    rw [hsqrt_η, hn_real]; dsimp [η]; have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
    have hsqrt2_le : √2 ≤ 3 / 2 :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)) ▸ Real.sqrt_le_sqrt (by norm_num)
    have hterm1 : (1 : ℝ) / 240 ≤ (1 / 10) / (16 * √2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    have hexp_le : Real.exp (-(1 / 100 : ℝ) * 1000000 / 6) ≤ 1 / 1000 := by
      rw [show -(1 / 100 : ℝ) * 1000000 / 6 = -(10000 / 6) by norm_num, Real.exp_neg]
      exact (inv_anti₀ (by norm_num : (0 : ℝ) < 1000)
        (by linarith [Real.add_one_le_exp (10000 / 6 : ℝ)])).trans_eq (by norm_num)
    linarith
  refine ⟨hasVCDim_constClass, by dsimp [η]; norm_num, by dsimp [η]; norm_num, hn_thresh,
    fun D ↦ ?_⟩
  suffices hmain : excessError constClass D η rampLearner n < optLoss constClass D + 1 / 360 by
    exact ⟨by rw [hsqrt_η]; linarith, by linarith⟩
  let p := popLoss D (fun _ ↦ false); have hopt_eq := (popLoss_const_eq D).2.2.2
  have hp_mem := popLoss_mem_Icc D (fun _ ↦ false)
  let barY (S : Fin n → ℝ × Bool) : ℝ := 1 - sampleLoss S (fun _ ↦ true)
  have hbarY_lip (S S' : Fin n → ℝ × Bool) : |barY S' - barY S| ≤ normHammingDist S S' := by
    rw [show barY S' - barY S = sampleLoss S (fun _ ↦ true) - sampleLoss S' (fun _ ↦ true) by
      dsimp [barY]; ring]; exact abs_sampleLoss_sub_le_normHammingDist S S' (fun _ ↦ true)
  rcases le_or_gt p (7 / 20) with hp_low | hp_gt
  · have hopt_p : optLoss constClass D = p := by rw [hopt_eq, min_eq_left (by linarith)]
    have htail := advLoss_rampLearner_tail_le D hn_pos (c := 0) ⟨le_rfl, zero_le_one⟩
      fun S hlt S' hS' ↦ by
        have hb := (abs_lt.mp hlt).2
        have hd := (abs_le.mp ((hbarY_lip S S').trans (mem_hammingBall_iff.mp hS'))).2
        dsimp only [rampMarginal]; rw [min_eq_right (by dsimp [barY, p] at hb hd; linarith),
          max_eq_left (by dsimp [barY, p] at hb hd; linarith)]
    rw [hn_real] at htail; rw [excessError_def, hopt_p]; dsimp [η, p] at htail ⊢
    linarith [hp_mem.1]
  · rcases le_or_gt (13 / 20) p with hp_high | hp_mid
    · have hopt_1p : optLoss constClass D = 1 - p := by rw [hopt_eq, min_eq_right (by linarith)]
      have htail := advLoss_rampLearner_tail_le D hn_pos (c := 1) ⟨zero_le_one, le_rfl⟩
        fun S hlt S' hS' ↦ by
          have hb := (abs_lt.mp hlt).1
          have hd := (abs_le.mp ((hbarY_lip S S').trans (mem_hammingBall_iff.mp hS'))).1
          dsimp only [rampMarginal]; rw [min_eq_left (by dsimp [barY, p] at hb hd; linarith),
            max_eq_right zero_le_one]
      rw [hn_real] at htail; rw [excessError_def, hopt_1p]; dsimp [η, p] at htail ⊢
      linarith [hp_mem.2]
    · have hopt_gt : 7 / 20 < optLoss constClass D := hopt_eq ▸ lt_min hp_gt (by linarith)
      have hramp_eq : rampLearner = RandomizedLearner.ofMarginal rampMarginal := rfl
      have hstab_le : predStability rampLearner D η n ≤ 1 / 20 := by
        rw [predStability_def]; refine pmfExpect_le_of_le_const
          (fun S ↦ pmfExpect_nonneg fun _ ↦ sSup_seed_ball_nonneg _ S _)
          fun S ↦ pmfExpect_le_of_le_const (fun _ ↦ sSup_seed_ball_nonneg _ S _) fun z ↦
            csSup_le ((hammingBall_nonempty (by dsimp [η]; norm_num) S).image _) ?_
        rintro _ ⟨S', hS', rfl⟩; dsimp only; rw [hramp_eq,
          seedExpect_labelLoss_ofMarginal_eq_abs_sub (rampMarginal_mem_Icc S' z.1)
            (rampMarginal_mem_Icc S z.1)]
        have hclamp := abs_clamp01_sub_le (5 * barY S' - 2) (5 * barY S - 2)
        have hlin : |(5 * barY S' - 2) - (5 * barY S - 2)| = 5 * |barY S' - barY S| := by
          rw [show (5 * barY S' - 2) - (5 * barY S - 2) = 5 * (barY S' - barY S) by ring,
            abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5)]
        have hdist := (hbarY_lip S S').trans (mem_hammingBall_iff.mp hS')
        dsimp [rampMarginal, barY, η] at hclamp hdist ⊢; linarith
      have hclean_le : learnerLoss D rampLearner n ≤ 13 / 20 := by
        rw [learnerLoss_def]; refine pmfExpect_le_of_le_const
          (fun _ ↦ pmfExpect_nonneg fun _ ↦ seedExpect_nonneg _) fun S ↦ ?_
        have hq := rampMarginal_mem_Icc S 0
        rw [show (fun z : ℝ × Bool ↦
            seedExpect fun r ↦ labelLoss (rampLearner.predict r S z.1) z.2) =
            fun z ↦ |rampMarginal S 0 - labelToReal z.2| by
          ext ⟨x, y⟩; rw [hramp_eq, seedExpect_labelLoss_eq_abs_marginal_sub,
            marginal_ofMarginal rampMarginal_mem_Icc]; rfl, pmfExpect_abs_sub_labelToReal D hq]
        dsimp [p] at hp_gt hp_mid; nlinarith [hq.1, hq.2]
      have hadv_le := advLoss_le_predStability_add_learnerLoss D
        (by norm_num : (0 : ℝ) ≤ 1 / 100) rampLearner n
      rw [excessError_def]; dsimp [η] at hstab_le ⊢; linarith
end Papers.arxiv_2506_03075
