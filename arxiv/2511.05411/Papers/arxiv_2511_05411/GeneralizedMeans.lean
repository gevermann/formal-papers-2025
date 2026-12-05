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

/-!
# Section 2 Recalls: Generalized Inverses and Generalized Quasi-Arithmetic Means

Paper-level 1-to-1 recalls in `namespace Papers.arxiv_2511_05411` of the four numbered lemmas and
equal-weights identity in Section 2 of Zsolt Páles and Paweł Pasteczka, *"Hölder- and
Minkowski-type inequalities for generalized quasi-arithmetic means"* (`arXiv:2511.05411v1`),
delegating directly to the canonical library proofs in
`PaperLib.Analysis.QuasiArithmeticMean.GeneralizedInverse` and
`PaperLib.Analysis.QuasiArithmeticMean.Basic` under standard Lean axioms.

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
  upper semicontinuity, and continuity transfer from $A_f^{[n]} \le A_g^{[n]}$ ($n \ge 2$).

## Source correspondence

- `PalPas25-HolMin.tex` (`arXiv:2511.05411v1`):
  - Section 2, Lemma 2.1 and Equation (2.1): `lemma_genInv_existsUnique`.
  - Section 2, Lemma 2.2: `lemma_genInv_comp`.
  - Section 2, Lemma 2.3: `lemma_genInv_ineq`.
  - Section 2, Equations (2.2)–(2.3) and equal-weights remark:
    `genQuasiArithMean_eq_weighted_of_const_weights`.
  - Section 2, Lemma 2.4: `lemma_semicontinuity_transfer`.
-/

public section

namespace Papers.arxiv_2511_05411

open Real Set

/-- Lemma 2.1 (`\Lem{SMF}`, `\Eq{SMF}`): for a strictly increasing function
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

/-- Lemma 2.2 (`\Lem{GI}`): composition principle for generalized inverses. For nonempty intervals
$I, J \subseteq \mathbb{R}$ and strictly increasing functions $g \colon I \to J$ and
$f \colon J \to \mathbb{R}$, $(f \circ g)^{(-1)} = g^{(-1)} \circ f^{(-1)}$ on
$\mathrm{conv}((f \circ g)(I))$. -/
theorem lemma_genInv_comp {I J : Set ℝ} [Nonempty I] [I.OrdConnected]
    [Nonempty J] [J.OrdConnected]
    {g : I → J} (hg : StrictMono g) {f : J → ℝ} (hf : StrictMono f) :
    EqOn (genInv (f ∘ g)) (fun y ↦ genInv (Subtype.val ∘ g) (genInv f y))
      (convexHull ℝ (Set.range (f ∘ g))) :=
  eqOn_genInv_comp hg hf

/-- Lemma 2.3 (`\Lem{ineq}`): for a strictly increasing function $f \colon I \to \mathbb{R}$ on a
nonempty open interval $I \subseteq \mathbb{R}$, $x \in I$, and $u \in \mathrm{conv}(f(I))$, the
strict and non-strict comparisons between $f^{(-1)}(u)$ and $x$ are characterized by the lower and
upper semicontinuous envelopes $f_-(x)$ and $f_+(x)$. -/
theorem lemma_genInv_ineq {I : Set ℝ} [Nonempty I] [I.OrdConnected] (hI : IsOpen I)
    {f : I → ℝ} (hf : StrictMono f) {x : I} {u : ℝ} (hu : u ∈ convexHull ℝ (Set.range f)) :
    (genInv f u < x ↔ u < lscEnvelope univ f x) ∧
      (genInv f u ≤ x ↔ u ≤ uscEnvelope univ f x) ∧
      (x < genInv f u ↔ uscEnvelope univ f x < u) ∧
      (x ≤ genInv f u ↔ lscEnvelope univ f x ≤ u) :=
  ⟨genInv_lt_iff hI hf hu, genInv_le_iff hI hf hu,
    lt_genInv_iff hI hf hu, le_genInv_iff hI hf hu⟩

/-- Section 2 equal-weights remark (line 258): for any $x \in I^n$ and constant weight vector
$\lambda \in \Lambda_n$, the unweighted and weighted generalized quasi-arithmetic means agree:
$A_f^{[n]}(x) = \widetilde{A}_f^{[n]}(x; \lambda)$. -/
theorem genQuasiArithMean_eq_weighted_of_const_weights {I : Set ℝ} [Nonempty I] (f : I → ℝ)
    {n : ℕ} (x : Fin n → I) {w : Fin n → ℝ} (hw : w ∈ weightCone n)
    (hconst : ∀ i j : Fin n, w i = w j) :
    genQuasiArithMean f n x = weightedGenQuasiArithMean f n x w :=
  genQuasiArithMean_eq_weightedGenQuasiArithMean_of_const_weights f x hw hconst

/-- Lemma 2.4 (`\Lem{SC}`): for $n \ge 2$, strictly increasing functions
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

end Papers.arxiv_2511_05411
