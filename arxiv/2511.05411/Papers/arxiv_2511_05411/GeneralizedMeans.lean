module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zsolt Páles and Paweł Pasteczka,
"Hölder- and Minkowski-type inequalities for generalized quasi-arithmetic means",
arXiv:2511.05411 (v1), https://arxiv.org/abs/2511.05411.
Original paper copyright (c) 2025 Zsolt Páles and Paweł Pasteczka, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.QuasiArithmeticMean.Basic

import Mathlib.Tactic.Linarith

/-!
# Section 2 Recalls: Generalized Inverses and Generalized Quasi-Arithmetic Means

Paper-level 1-to-1 recalls in `namespace Papers.arxiv_2511_05411` of the four numbered lemmas and
equal-weights identity in Section 2 of Zsolt Páles and Paweł Pasteczka, *"Hölder- and
Minkowski-type inequalities for generalized quasi-arithmetic means"* (`arXiv:2511.05411v1`),
together with a sharpness counterexample showing that openness of the interval `I` cannot be dropped
in Lemma 2.4 (`lemma_semicontinuity_transfer`), under standard Lean axioms.

## Main declarations

- `lemma_genInv_existsUnique`: Lemma 2.1 and Equation (2.1): existence and uniqueness of
  the increasing left inverse $f^{(-1)} \colon \mathrm{conv}(f(I)) \to I$, continuity of
  $f^{(-1)}$ on $\mathrm{conv}(f(I))$, and right-inverse identity $(f \circ f^{(-1)})(y) = y$ for
  all $y \in f(I)$.
- `lemma_genInv_comp`: Lemma 2.2: composition law
  $(f \circ g)^{(-1)} = g^{(-1)} \circ f^{(-1)}$ on $\mathrm{conv}((f \circ g)(I))$.
- `lemma_genInv_ineq`: Lemma 2.3: the four order equivalences comparing
  $f^{(-1)}(u)$ with $x \in I$ via the lower and upper semicontinuous envelopes $f_-, f_+$.
- `genQuasiArithMean_eq_weighted_of_const_weights`: Section 2 equal-weights identity
  $A_f^{[n]}(x) = \widetilde{A}_f^{[n]}(x; \lambda)$ for constant weights
  $\lambda \in \Lambda_n$.
- `lemma_semicontinuity_transfer`: Lemma 2.4: pointwise lower semicontinuity,
  upper semicontinuity, and continuity transfer from $A_f^{[n]} \le A_g^{[n]}$ ($n \ge 2$) on a
  nonempty open interval $I$.
- `lemma_semicontinuity_transfer_not_open_counterexample`: sharpness counterexample on
  $I = [0, 1]$ showing that Lemma 2.4(iii) fails without the open-interval hypothesis.

## Source correspondence

- `PalPas25-HolMin.tex` (`arXiv:2511.05411v1`):
  - Section 2, Lemma 2.1 and Equation (2.1): `lemma_genInv_existsUnique`.
  - Section 2, Lemma 2.2: `lemma_genInv_comp`.
  - Section 2, Lemma 2.3: `lemma_genInv_ineq`.
  - Section 2, Equations (2.2)–(2.3) and equal-weights remark:
    `genQuasiArithMean_eq_weighted_of_const_weights`.
  - Section 2, Lemma 2.4: `lemma_semicontinuity_transfer`,
    `lemma_semicontinuity_transfer_not_open_counterexample`.

## Formalization Notes

- Lemma 2.4 (`PalPas25-HolMin.tex:261–267`) omits the word "open" for the interval $I$, whereas on
  non-open intervals such as $I = [0, 1]$ with $g(x) = x$, $f(0) = 0$, and $f(x) = x + 1$
  ($x > 0$), the comparison $A_f^{[2]}(x) \le A_g^{[2]}(x)$ holds everywhere on $I^2$ and $g$ is
  continuous at $0$, yet $f$ is discontinuous at $0$
  (`lemma_semicontinuity_transfer_not_open_counterexample`). Thus `lemma_semicontinuity_transfer`
  explicitly includes `(hI : IsOpen I)`. By contrast, Lemma 2.3 (`lemma_genInv_ineq`) holds on
  any nonempty interval $I$ and is formalized without `IsOpen I`.
-/

public section

namespace Papers.arxiv_2511_05411

open Real Set

/-- Lemma 2.1 and Equation (2.1) (`PalPas25-HolMin.tex:199–204`): for a strictly increasing function
$f \colon I \to \mathbb{R}$ on a nonempty interval $I \subseteq \mathbb{R}$, there exists a unique
monotone left inverse $f^{(-1)} \colon \mathrm{conv}(f(I)) \to I$, realized by `Real.genInv f`,
which is continuous on $\mathrm{conv}(f(I))$ and satisfies $f(f^{(-1)}(y)) = y$ for all
$y \in f(I)$. -/
theorem lemma_genInv_existsUnique {I : Set ℝ} [Nonempty I] [I.OrdConnected]
    {f : I → ℝ} (hf : StrictMono f) :
    (∃! g : convexHull ℝ (Set.range f) → I,
        Monotone g ∧ ∀ x : I, g ⟨f x, mem_convexHull_range_self f x⟩ = x) ∧
      MonotoneOn (genInv f) (convexHull ℝ (Set.range f)) ∧
      Function.LeftInverse (genInv f) f ∧
      ContinuousOn (genInv f) (convexHull ℝ (Set.range f)) ∧
      ∀ y ∈ Set.range f, f (genInv f y) = y :=
  ⟨existsUnique_monotoneOn_leftInv hf, monotoneOn_genInv hf, leftInverse_genInv hf,
    continuousOn_genInv hf, fun _ hy ↦ apply_genInv_of_mem_range hf hy⟩

/-- Lemma 2.2 (`PalPas25-HolMin.tex:227–229`): composition principle for generalized inverses. For
nonempty intervals $I, J \subseteq \mathbb{R}$ and strictly increasing functions $g \colon I \to J$
and $f \colon J \to \mathbb{R}$, $(f \circ g)^{(-1)} = g^{(-1)} \circ f^{(-1)}$ on
$\mathrm{conv}((f \circ g)(I))$. -/
theorem lemma_genInv_comp {I J : Set ℝ} [Nonempty I] [I.OrdConnected]
    [Nonempty J] [J.OrdConnected]
    {g : I → J} (hg : StrictMono g) {f : J → ℝ} (hf : StrictMono f) :
    EqOn (genInv (f ∘ g)) (fun y ↦ genInv (Subtype.val ∘ g) (genInv f y))
      (convexHull ℝ (Set.range (f ∘ g))) :=
  eqOn_genInv_comp hg hf

private lemma genInv_lt_iff_general {I : Set ℝ} [Nonempty I] [I.OrdConnected]
    {f : I → ℝ} (hf : StrictMono f) {x : I} {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) :
    genInv f u < x ↔ u < lscEnvelope univ f x := by
  constructor
  · intro hlt
    have hlt' : (genInv f u : ℝ) < (x : ℝ) := hlt
    let m : I := ⟨((genInv f u : ℝ) + (x : ℝ)) / 2,
      Set.OrdConnected.out' (genInv f u).2 x.2 ⟨by linarith, by linarith⟩⟩
    have hm1 : genInv f u < m := show (genInv f u : ℝ) < ((genInv f u : ℝ) + (x : ℝ)) / 2 by
      linarith
    have hm2 : m < x := show ((genInv f u : ℝ) + (x : ℝ)) / 2 < (x : ℝ) by linarith
    exact (lt_apply_of_genInv_lt hf hu hm1).trans_le
      (Monotone.le_lscEnvelope_univ_of_lt hf.monotone hm2)
  · intro hlt
    by_cases hleft : ∃ a : I, a < x
    · obtain ⟨a, ha⟩ := hleft
      by_contra! hle
      have hy_le : ∀ y : I, y < x → f y ≤ u :=
        fun y hy ↦ apply_le_of_lt_genInv hf hu (hy.trans_le hle)
      have hU₀ : (Subtype.val ⁻¹' Ioi (a : ℝ)) ∈ lscNbhdSet univ f x := by
        refine mem_lscNbhdSet_iff.mpr
          ⟨isOpen_Ioi.preimage continuous_subtype_val, ha, f a, ?_⟩
        rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
        exact hf.monotone (le_of_lt hy)
      have hlsc_le : lscEnvelope univ f x ≤ u := by
        rw [lscEnvelope_apply]
        refine csSup_le ⟨_, _, hU₀, rfl⟩ ?_
        rintro _ ⟨U, hU, rfl⟩
        obtain ⟨hU_open, hxU, hbdd⟩ := mem_lscNbhdSet_iff.mp hU
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
        let s : ℝ := max (a : ℝ) ((x : ℝ) - r / 2)
        have ha' : (a : ℝ) < (x : ℝ) := ha
        have hs_mem : s ∈ I :=
          Set.OrdConnected.out' a.2 x.2 ⟨le_max_left _ _, max_le ha'.le (by linarith)⟩
        let y : I := ⟨s, hs_mem⟩
        have hy_lt : y < x := max_lt ha' (by linarith)
        have hy_dist : dist y x < r := by
          change |s - (x : ℝ)| < r
          have hpos : 0 < (x : ℝ) - s := sub_pos.mpr hy_lt
          rw [abs_sub_comm, abs_of_pos hpos]
          have h1 : (x : ℝ) - r / 2 ≤ s := le_max_right _ _
          linarith
        exact (csInf_le hbdd ⟨y, ⟨hball hy_dist, mem_univ y⟩, rfl⟩).trans (hy_le y hy_lt)
      exact not_le_of_gt hlt hlsc_le
    · push Not at hleft
      exfalso
      obtain ⟨a, _, hau, _⟩ := mem_convexHull_range_iff.mp hu
      have hfx_u : f x ≤ u := (hf.monotone (hleft a)).trans hau
      have hU₀ : Set.univ ∈ lscNbhdSet univ f x :=
        mem_lscNbhdSet_iff.mpr ⟨isOpen_univ, mem_univ x, f x, by
          rintro _ ⟨y, -, rfl⟩; exact hf.monotone (hleft y)⟩
      have hlsc_le : lscEnvelope univ f x ≤ f x := by
        rw [lscEnvelope_apply]
        refine csSup_le ⟨_, _, hU₀, rfl⟩ ?_
        rintro _ ⟨U, hU, rfl⟩
        obtain ⟨-, hxU, hbdd⟩ := mem_lscNbhdSet_iff.mp hU
        exact csInf_le hbdd ⟨x, ⟨hxU, mem_univ x⟩, rfl⟩
      linarith

private lemma lt_genInv_iff_general {I : Set ℝ} [Nonempty I] [I.OrdConnected]
    {f : I → ℝ} (hf : StrictMono f) {x : I} {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) :
    x < genInv f u ↔ uscEnvelope univ f x < u := by
  constructor
  · intro hlt
    have hlt' : (x : ℝ) < (genInv f u : ℝ) := hlt
    let m : I := ⟨((x : ℝ) + (genInv f u : ℝ)) / 2,
      Set.OrdConnected.out' x.2 (genInv f u).2 ⟨by linarith, by linarith⟩⟩
    have hm_gt : (x : ℝ) < (m : ℝ) := by dsimp [m]; linarith
    let m' : I := ⟨((x : ℝ) + (m : ℝ)) / 2,
      Set.OrdConnected.out' x.2 m.2 ⟨by linarith, by linarith⟩⟩
    have hm : m < genInv f u := show ((x : ℝ) + (genInv f u : ℝ)) / 2 < (genInv f u : ℝ) by
      linarith
    have hm'm : m' < m := show ((x : ℝ) + (m : ℝ)) / 2 < (m : ℝ) by linarith
    have hxm' : x < m' := show (x : ℝ) < ((x : ℝ) + (m : ℝ)) / 2 by linarith
    exact (Monotone.uscEnvelope_univ_le_of_lt hf.monotone hxm').trans_lt
      ((hf hm'm).trans_le (apply_le_of_lt_genInv hf hu hm))
  · intro hlt
    by_cases hright : ∃ b : I, x < b
    · obtain ⟨b, hb⟩ := hright
      by_contra! hle
      have hy_gt : ∀ y : I, x < y → u < f y :=
        fun y hy ↦ lt_apply_of_genInv_lt hf hu (hle.trans_lt hy)
      have hU₀ : (Subtype.val ⁻¹' Iio (b : ℝ)) ∈ uscNbhdSet univ f x := by
        refine mem_uscNbhdSet_iff.mpr
          ⟨isOpen_Iio.preimage continuous_subtype_val, hb, f b, ?_⟩
        rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
        exact hf.monotone (le_of_lt hy)
      have husc_ge : u ≤ uscEnvelope univ f x := by
        rw [uscEnvelope_apply]
        refine le_csInf ⟨_, _, hU₀, rfl⟩ ?_
        rintro _ ⟨U, hU, rfl⟩
        obtain ⟨hU_open, hxU, hbdd⟩ := mem_uscNbhdSet_iff.mp hU
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open x hxU
        let s : ℝ := min (b : ℝ) ((x : ℝ) + r / 2)
        have hb' : (x : ℝ) < (b : ℝ) := hb
        have hs_mem : s ∈ I :=
          Set.OrdConnected.out' x.2 b.2 ⟨le_min hb'.le (by linarith), min_le_left _ _⟩
        let y : I := ⟨s, hs_mem⟩
        have hy_gt' : x < y := lt_min hb' (by linarith)
        have hy_dist : dist y x < r := by
          change |s - (x : ℝ)| < r
          have hpos : 0 < s - (x : ℝ) := sub_pos.mpr hy_gt'
          rw [abs_of_pos hpos]
          have h1 : s ≤ (x : ℝ) + r / 2 := min_le_right _ _
          linarith
        exact (hy_gt y hy_gt').le.trans (le_csSup hbdd ⟨y, ⟨hball hy_dist, mem_univ y⟩, rfl⟩)
      exact not_le_of_gt hlt husc_ge
    · push Not at hright
      exfalso
      obtain ⟨_, b, _, hub⟩ := mem_convexHull_range_iff.mp hu
      have hu_fx : u ≤ f x := hub.trans (hf.monotone (hright b))
      have hU₀ : Set.univ ∈ uscNbhdSet univ f x :=
        mem_uscNbhdSet_iff.mpr ⟨isOpen_univ, mem_univ x, f x, by
          rintro _ ⟨y, -, rfl⟩; exact hf.monotone (hright y)⟩
      have hfx_le_usc : f x ≤ uscEnvelope univ f x := by
        rw [uscEnvelope_apply]
        refine le_csInf ⟨_, _, hU₀, rfl⟩ ?_
        rintro _ ⟨U, hU, rfl⟩
        obtain ⟨-, hxU, hbdd⟩ := mem_uscNbhdSet_iff.mp hU
        exact le_csSup hbdd ⟨x, ⟨hxU, mem_univ x⟩, rfl⟩
      linarith

/-- Lemma 2.3 (`PalPas25-HolMin.tex:241–249`): for a strictly increasing function
$f \colon I \to \mathbb{R}$ on a nonempty interval $I \subseteq \mathbb{R}$, $x \in I$, and
$u \in \mathrm{conv}(f(I))$, the strict and non-strict comparisons between $f^{(-1)}(u)$ and $x$
are characterized by the lower and upper semicontinuous envelopes $f_-(x)$ and $f_+(x)$. -/
theorem lemma_genInv_ineq {I : Set ℝ} [Nonempty I] [I.OrdConnected]
    {f : I → ℝ} (hf : StrictMono f) {x : I} {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) :
    (genInv f u < x ↔ u < lscEnvelope univ f x) ∧
      (genInv f u ≤ x ↔ u ≤ uscEnvelope univ f x) ∧
      (x < genInv f u ↔ uscEnvelope univ f x < u) ∧
      (x ≤ genInv f u ↔ lscEnvelope univ f x ≤ u) :=
  ⟨genInv_lt_iff_general hf hu,
    by rw [← not_lt, lt_genInv_iff_general hf hu, not_lt],
    lt_genInv_iff_general hf hu,
    by rw [← not_lt, genInv_lt_iff_general hf hu, not_lt]⟩

/-- Section 2 equal-weights remark (line 258): for any $x \in I^n$ and constant weight vector
$\lambda \in \Lambda_n$, the unweighted and weighted generalized quasi-arithmetic means agree:
$A_f^{[n]}(x) = \widetilde{A}_f^{[n]}(x; \lambda)$. -/
theorem genQuasiArithMean_eq_weighted_of_const_weights {I : Set ℝ} [Nonempty I] (f : I → ℝ)
    {n : ℕ} (x : Fin n → I) {w : Fin n → ℝ} (hw : w ∈ weightCone n)
    (hconst : ∀ i j : Fin n, w i = w j) :
    genQuasiArithMean f n x = weightedGenQuasiArithMean f n x w :=
  genQuasiArithMean_eq_weightedGenQuasiArithMean_of_const_weights f x hw hconst

/-- Lemma 2.4 (`PalPas25-HolMin.tex:261–267`): for $n \ge 2$, strictly increasing functions
$f, g \colon I \to \mathbb{R}$ on a nonempty open interval $I \subseteq \mathbb{R}$, and $t \in I$
such that $A_f^{[n]}(x) \le A_g^{[n]}(x)$ for all $x \in I^n$:
(i) lower semicontinuity of $g$ at $t$ implies lower semicontinuity of $f$ at $t$;
(ii) upper semicontinuity of $f$ at $t$ implies upper semicontinuity of $g$ at $t$;
(iii) $f$ is continuous at $t$ if and only if $g$ is continuous at $t$. -/
theorem lemma_semicontinuity_transfer {I : Set ℝ} [Nonempty I] [I.OrdConnected] (hI : IsOpen I)
    {f g : I → ℝ} (hf : StrictMono f) (hg : StrictMono g) {n : ℕ} (hn : 1 < n)
    (hfg : ∀ x : Fin n → I, genQuasiArithMean f n x ≤ genQuasiArithMean g n x) (t : I) :
    (LowerSemicontinuousAt g t → LowerSemicontinuousAt f t) ∧
      (UpperSemicontinuousAt f t → UpperSemicontinuousAt g t) ∧
      (ContinuousAt f t ↔ ContinuousAt g t) :=
  ⟨fun hgt ↦ lowerSemicontinuousAt_of_genQuasiArithMean_le hI hf hg hn hfg hgt,
    fun hft ↦ upperSemicontinuousAt_of_genQuasiArithMean_le hI hf hg hn hfg hft,
    continuousAt_iff_of_genQuasiArithMean_le hI hf hg hn hfg t⟩

/-- Sharpness of `hI : IsOpen I` in `lemma_semicontinuity_transfer`: on the closed interval
$I = [0, 1]$, taking $g(x) = x$ and $f(0) = 0$, $f(x) = x + 1$ ($x > 0$) yields strictly increasing
functions with $A_f^{[2]}(x) \le A_g^{[2]}(x)$ for all $x \in I^2$ and $g$ continuous at $0$, yet
$f$ is discontinuous at $0$. -/
theorem lemma_semicontinuity_transfer_not_open_counterexample :
    let I : Set ℝ := Set.Icc 0 1
    let f : I → ℝ := fun x ↦ if (x : ℝ) = 0 then 0 else (x : ℝ) + 1
    let g : I → ℝ := Subtype.val
    let t : I := ⟨0, le_rfl, zero_le_one⟩
    StrictMono f ∧ StrictMono g ∧
      (∀ x : Fin 2 → I, genQuasiArithMean f 2 x ≤ genQuasiArithMean g 2 x) ∧
      ContinuousAt g t ∧ ¬ ContinuousAt f t := by
  let I : Set ℝ := Set.Icc 0 1
  let f : I → ℝ := fun x ↦ if (x : ℝ) = 0 then 0 else (x : ℝ) + 1
  let g : I → ℝ := Subtype.val
  let t : I := ⟨0, le_rfl, zero_le_one⟩
  have hf : StrictMono f := by
    intro x y hxy
    have hx0 : 0 ≤ (x : ℝ) := x.2.1
    have hxy' : (x : ℝ) < (y : ℝ) := hxy
    dsimp only [f]
    split_ifs <;> linarith
  have hg : StrictMono g := fun _ _ h ↦ h
  have hle : ∀ x : Fin 2 → I, genQuasiArithMean f 2 x ≤ genQuasiArithMean g 2 x := by
    intro x
    let m : I := ⟨((x 0 : ℝ) + (x 1 : ℝ)) / 2,
      ⟨by linarith [(x 0).2.1, (x 1).2.1], by linarith [(x 0).2.2, (x 1).2.2]⟩⟩
    have hconc : (f (x 0) + f (x 1)) / 2 ≤ f m := by
      have hx0 : 0 ≤ (x 0 : ℝ) := (x 0).2.1
      have hx1 : 0 ≤ (x 1 : ℝ) := (x 1).2.1
      by_cases h0 : (x 0 : ℝ) = 0 <;> by_cases h1 : (x 1 : ℝ) = 0
      · have hm0 : (m : ℝ) = 0 := by dsimp [m]; linarith
        dsimp only [f]
        rw [ite_eq_left h0, ite_eq_left h1, ite_eq_left hm0]
        norm_num
      · have hx1_pos : 0 < (x 1 : ℝ) := lt_of_le_of_ne hx1 (Ne.symm h1)
        have hm_ne : (m : ℝ) ≠ 0 := by dsimp [m]; linarith
        dsimp only [f, m]
        rw [ite_eq_left h0, ite_eq_right h1, ite_eq_right hm_ne]
        linarith
      · have hx0_pos : 0 < (x 0 : ℝ) := lt_of_le_of_ne hx0 (Ne.symm h0)
        have hm_ne : (m : ℝ) ≠ 0 := by dsimp [m]; linarith
        dsimp only [f, m]
        rw [ite_eq_right h0, ite_eq_left h1, ite_eq_right hm_ne]
        linarith
      · have hx0_pos : 0 < (x 0 : ℝ) := lt_of_le_of_ne hx0 (Ne.symm h0)
        have hx1_pos : 0 < (x 1 : ℝ) := lt_of_le_of_ne hx1 (Ne.symm h1)
        have hm_ne : (m : ℝ) ≠ 0 := by dsimp [m]; linarith
        dsimp only [f, m]
        rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right hm_ne]
        linarith
    have hf_le : genQuasiArithMean f 2 x ≤ m := by
      rw [genQuasiArithMean_def]
      refine genInv_le_of_le hf (avg_mem_convexHull_range f zero_lt_two x) ?_
      simpa only [Fin.sum_univ_two, Nat.cast_ofNat] using hconc
    have hg_eq : genQuasiArithMean g 2 x = m := by
      have hcont_g : Continuous g := continuous_subtype_val
      have heq := apply_genQuasiArithMean_of_continuous hg hcont_g zero_lt_two x
      exact Subtype.ext (by simpa only [g, Fin.sum_univ_two, Nat.cast_ofNat] using heq)
    exact hf_le.trans_eq hg_eq.symm
  refine ⟨hf, hg, hle, continuous_subtype_val.continuousAt, ?_⟩
  intro hc
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousAt_iff.mp hc (1 / 2) (by norm_num)
  let r : ℝ := min (δ / 2) 1
  have hr_pos : 0 < r := lt_min (half_pos hδ) zero_lt_one
  have hr_le : r ≤ 1 := min_le_right _ _
  have hr_lt : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  let y : I := ⟨r, hr_pos.le, hr_le⟩
  have hy_dist : dist y t < δ := by
    change |r - 0| < δ
    simpa [abs_of_pos hr_pos] using hr_lt
  have hval := hdist hy_dist
  dsimp only at hval
  rw [ite_eq_right (show (y : ℝ) ≠ 0 from hr_pos.ne'),
    ite_eq_left (show (t : ℝ) = 0 from rfl), Real.dist_eq, sub_zero,
    abs_of_pos (show 0 < (y : ℝ) + 1 by change 0 < r + 1; linarith)] at hval
  change r + 1 < 1 / 2 at hval
  linarith

end Papers.arxiv_2511_05411
