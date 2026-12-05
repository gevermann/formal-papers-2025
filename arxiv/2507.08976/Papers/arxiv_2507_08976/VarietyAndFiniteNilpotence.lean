module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Matthew Evans, "Nilpotent BCK-algebras",
   arXiv:2507.08976, https://arxiv.org/abs/2507.08976v3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Papers.arxiv_2507_08976.CentralSeries
import Papers.arxiv_2507_08976.NilpotenceProperties

/-!
# Variety Characterization of $\mathtt{BCK}_c$ and Non-Maximal Subalgebra

This module formalizes Section 5 (`\label{nilp props}`, `Nilpotent_BCK-algebras__draft_2_.tex`,
lines 703–841) of C. Matthew Evans, *Nilpotent BCK-algebras* (`arXiv:2507.08976`, v3):

## Main declarations

- **Pseudovariety of nilpotent members in a variety** (`variety_nilpotent_isPseudovariety`,
  `nonVacuity_variety_nilpotent_isPseudovariety`): for any class `P` closed under subalgebras,
  finite binary products, and surjective `BCKHom` images (and optionally arbitrary surjective
  $(2, 0)$-homomorphic images inside $\mathtt{BCK}$), `{A | P A ∧ IsNilpotent A}` inherits the
  same closures.
- **Lemma 5.3 & quasivariety closure of $\mathtt{BCK}_c$**
  (`forall_iteratedPseudoComm_of_nilpotentClass_le`,
  `not_nilpotentClass_le_of_iteratedPseudoComm_ne_zero`,
  `nilpotentClass_le_one_iff_forall_pseudoComm`,
  `BCKSubalgebra.isNilpotent_and_nilpotenceClass_le`,
  `isNilpotent_and_nilpotenceClass_le_of_bijective`, `lowerCentralSeries_pi_le`,
  `isNilpotent_and_nilpotenceClass_le_pi`, `productSubtractiveBCKAlgebra`, `product_coe_eq_coe`,
  `product_zero`, `product_bckSub`, `product_pseudoComm`, `mem_lowerCentralSeries_product`,
  `isNilpotent_and_nilpotenceClass_le_product`, `isNilpotent_and_nilpotenceClass_le_ultraproduct`,
  `isQuasivariety_nilpotentClassLe`, `nonVacuity_quasivariety_nilpotentClassLe`): forward
  vanishing of $(c + 1)$-argument left-normed pseudocommutators in $\mathtt{BCK}_c$, its
  contrapositive, the $c \le 1$ equivalence, and full quasivariety closure of $\mathtt{BCK}_c$
  under bijective homomorphic images, subalgebras, arbitrary indexed direct products, reduced
  products, and ultraproducts.
- **Theorem 5.4 & Wroński's algebra $\mathbf{U}$** (`WronskiElem.sub`, `WronskiElem.sub_def`,
  `WronskiElem.instSubtractiveBCKAlgebra`, `WronskiElem.pseudoComm_a_b`,
  `WronskiElem.pseudoComm_b_a`, `WronskiElem.pseudoComm_num_left`,
  `WronskiElem.pseudoComm_num_right`, `WronskiElem.pseudoComm_a_a`, `WronskiElem.pseudoComm_b_b`,
  `WronskiElem.derivedSubalgebra_iff`, `WronskiElem.isNilpotent`,
  `WronskiElem.nilpotenceClass_eq_two`, `WronskiElem.not_exists_quotient_subtractiveBCKAlgebra`,
  `isCommutative_of_surjective`, `exists_commutative_subtractiveBCKAlgebra_of_surjective`,
  `not_closed_under_homImages_nilpotentClassLe`, `closedUnderMagmaHomImages_nilpotentClassLe_iff`,
  `closedUnderMagmaHomImages_nilpotentClassLe_zero`,
  `closedUnderMagmaHomImages_nilpotentClassLe_iff_all`,
  `closedUnderVariety_nilpotentClassLe_iff`, `isVariety_nilpotentClassLe_iff_all`): Wroński's
  3-sorted BCK-algebra $\mathbf{U}$ of nilpotence class $2$ admitting a non-BCK
  $(2, 0)$-homomorphic image, proving that $\mathtt{BCK}_c$ ($c \ge 1$) is a BCK-variety if and
  only if $c = 1$ (and for all $c \in \mathbb{N}$ if and only if $c = 0$ or $c = 1$).
- **Lemma `\ref{A-M subalg}`** (`nonMaximalSubalgebra`, `mem_nonMaximalSubalgebra`,
  `derivedSubalgebra_le_nonMaximalSubalgebra`): for every nontrivial BCK-algebra $\mathbf{A}$,
  the non-maximal elements $\mathbf{A} \setminus M$ form a subalgebra containing $\mathbf{A}'$.

## Source correspondence

Corresponds to `Nilpotent_BCK-algebras__draft_2_.tex` (v3,
Section 5, lines 703–841):

- Pseudovariety remark (`Nilpotent_BCK-algebras__draft_2_.tex:703`):
  `variety_nilpotent_isPseudovariety`, `nonVacuity_variety_nilpotent_isPseudovariety`.
- Lemma 5.3 and $\mathtt{BCK}_c$ quasivariety closure
  (`Nilpotent_BCK-algebras__draft_2_.tex:725-739`):
  `forall_iteratedPseudoComm_of_nilpotentClass_le`,
  `not_nilpotentClass_le_of_iteratedPseudoComm_ne_zero`,
  `nilpotentClass_le_one_iff_forall_pseudoComm`,
  `BCKSubalgebra.isNilpotent_and_nilpotenceClass_le`,
  `isNilpotent_and_nilpotenceClass_le_of_bijective`, `lowerCentralSeries_pi_le`,
  `isNilpotent_and_nilpotenceClass_le_pi`, `productSubtractiveBCKAlgebra`,
  `mem_lowerCentralSeries_product`, `isNilpotent_and_nilpotenceClass_le_product`,
  `isNilpotent_and_nilpotenceClass_le_ultraproduct`, `isQuasivariety_nilpotentClassLe`,
  `nonVacuity_quasivariety_nilpotentClassLe`.
- Theorem 5.4 and Wroński's algebra $\mathbf{U}$
  (`Nilpotent_BCK-algebras__draft_2_.tex:741-806`): `WronskiElem.*`,
  `isCommutative_of_surjective`, `exists_commutative_subtractiveBCKAlgebra_of_surjective`,
  `not_closed_under_homImages_nilpotentClassLe`, `closedUnderMagmaHomImages_nilpotentClassLe_iff`,
  `closedUnderMagmaHomImages_nilpotentClassLe_zero`,
  `closedUnderMagmaHomImages_nilpotentClassLe_iff_all`,
  `closedUnderVariety_nilpotentClassLe_iff`, `isVariety_nilpotentClassLe_iff_all`.
- Lemma `\ref{A-M subalg}` (`Nilpotent_BCK-algebras__draft_2_.tex:814-823`):
  `nonMaximalSubalgebra`, `mem_nonMaximalSubalgebra`, `derivedSubalgebra_le_nonMaximalSubalgebra`.

## Formalization notes

In `Nilpotent_BCK-algebras__draft_2_.tex` (v3, Section 5), two distinct issues affect Lemma 5.3
(lines 727–737):

1. **Literal `c`-variable off-by-one discrepancy**: A left-normed pseudocommutator
   $[x, y_1, \dots, y_c]$ has weight $c + 1$ ($c + 1$ arguments), whereas the literal statement
   $[x_1, x_2, \dots, x_c] = 0$ (line 728) has only $c$ arguments (characterizing
   $\mathtt{BCK}_{c-1}$ for $c \ge 1$). For $c = 2$, both $\mathbf{B}$ (`Alg3`) and Wroński's
   algebra $\mathbf{U}$ (`WronskiElem`) have nilpotence class $2$ ($\in \mathtt{BCK}_2$) yet have
   non-zero binary pseudocommutators, refuting the literal statement (verified in
   `Papers/arxiv_2507_08976/ErrataCounterexamples.lean` by `alg3_disproves_lemma53_literal` and
   `wronski_disproves_lemma53_literal`).
2. **$Z_c(\mathbf{A}) = \mathbf{A}$ proof gap**: The source proof of the backward direction
   (line 732) concludes $\mathbf{A} \in \mathtt{BCK}_c$ from $Z_c(\mathbf{A}) = \mathbf{A}$, which
   fails because the subalgebra-generated upper series $Z_n(\mathbf{A})$ need not form an
   ascending central series (refuted in `Papers/arxiv_2507_08976/ErrataCounterexamples.lean`
   by `upperSeriesCounterexample_disproves_centralSeries_and_corollaries`).

With the shifted $(c + 1)$-argument formulation (`ys.length = c`), the forward direction
(`forall_iteratedPseudoComm_of_nilpotentClass_le`), its contrapositive
(`not_nilpotentClass_le_of_iteratedPseudoComm_ne_zero`), the $c \le 1$ equivalence
(`nilpotentClass_le_one_iff_forall_pseudoComm`), and full quasivariety closure of $\mathtt{BCK}_c$
(`isQuasivariety_nilpotentClassLe`, proved directly via `lowerCentralSeries`) all hold
unconditionally.

In lines 808–841 of `Nilpotent_BCK-algebras__draft_2_.tex`, under the v3 definition
$x \wedge y := x \cdot (x \cdot y)$, Dudek's inequality $[x, y] < x$ for $x \ne 0$ (Lemma
`\ref{lem1}`, lines 810–812), Theorem `\ref{fin = nil}` (finite-height nilpotence, lines
827–837), and its Corollary (nilpotence of finite BCK-algebras, lines 839–841) are false
(`ChainBCK 2` and `Alg1` refute Lemma `\ref{lem1}` via `chainBCK2_disproves_dudek_lem1` and
`alg1_disproves_dudek_lem1`; `ChainBCK 2` is a 3-element chain of height $3$ that is not
nilpotent, refuting Theorem `\ref{fin = nil}` and its Corollary via
`chainBCK2_disproves_finite_isNilpotent`, and `ChainBCK 3` is non-nilpotent, refuting the
Example `\ref{Mn's}` class-$n$ claim via `chainBCK3_disproves_example_Mn` in
`Papers/arxiv_2507_08976/ErrataCounterexamples.lean`). Those three false Section 5 claims are
omitted. Lemma `\ref{A-M subalg}` (`derivedSubalgebra_le_nonMaximalSubalgebra`, lines 814–823)
holds unconditionally and is proved here directly from $[x, y] \le x$ and $[x, y] \le y$.
-/

namespace Papers.arxiv_2507_08976

open SubtractiveBCKAlgebra

public section

section VarietyAndWronski

/-- Lemma 5.3 (forward direction, `Nilpotent_BCK-algebras__draft_2_.tex:727-729`): If
$\mathbf{A}$ is nilpotent of class at most $c$, then every $c$-fold left-normed
pseudocommutator vanishes: $[x, y_1, \dots, y_c] = 0$. -/
theorem forall_iteratedPseudoComm_of_nilpotentClass_le
    {A : Type*} [SubtractiveBCKAlgebra A] {c : ℕ}
    (hc : IsNilpotent A ∧ nilpotenceClass A ≤ c) (x : A) (ys : List A) (hys : ys.length = c) :
    iteratedPseudoComm x ys = 0 := by
  have hbot : lowerCentralSeries A c = ⊥ := (isNilpotent_and_nilpotenceClass_le_iff c).1 hc
  have hmem : iteratedPseudoComm x ys ∈ lowerCentralSeries A c :=
    hys ▸ iteratedPseudoComm_mem_lowerCentralSeries x ys
  rwa [hbot, BCKSubalgebra.mem_bot] at hmem

/-- Lemma 5.3 (contrapositive, `Nilpotent_BCK-algebras__draft_2_.tex:734-736`):
If $[x, y_1, \dots, y_c] \ne 0$ for some $x, y_1, \dots, y_c \in \mathbf{A}$, then
$\mathbf{A} \notin \mathtt{BCK}_c$. -/
theorem not_nilpotentClass_le_of_iteratedPseudoComm_ne_zero
    {A : Type*} [SubtractiveBCKAlgebra A] {x : A} {ys : List A}
    (hne : iteratedPseudoComm x ys ≠ 0) :
    ¬ (IsNilpotent A ∧ nilpotenceClass A ≤ ys.length) :=
  fun hc ↦ hne (forall_iteratedPseudoComm_of_nilpotentClass_le hc x ys rfl)

/-- Lemma 5.3 (`Nilpotent_BCK-algebras__draft_2_.tex:727-729`, $c \le 1$ equivalence):
$\mathbf{A} \in \mathtt{BCK}_1$ if and only if $[x, y] = 0$ for all $x, y \in \mathbf{A}$. -/
theorem nilpotentClass_le_one_iff_forall_pseudoComm (A : Type*) [SubtractiveBCKAlgebra A] :
    IsNilpotent A ∧ nilpotenceClass A ≤ 1 ↔ ∀ x y : A, pseudoComm x y = 0 := by
  constructor
  · intro hc x y
    exact forall_iteratedPseudoComm_of_nilpotentClass_le hc x [y] rfl
  · intro h
    refine (isCommutative_iff_nilpotenceClass_le_one A).1 fun x y ↦ ?_
    exact bckMeet_comm_of_pseudoComm_eq_zero (h x y) (h y x)

namespace WronskiElem

/-- Subtraction operation on Wroński's algebra $\mathbf{U}$
(`Nilpotent_BCK-algebras__draft_2_.tex:750-759`). -/
@[expose]
def sub : WronskiElem → WronskiElem → WronskiElem
  | num n, num m => num (n - m)
  | num _, a _ => num 0
  | num _, b _ => num 0
  | a n, num m => a (n + m)
  | b n, num m => b (n + m)
  | a n, a m => num (m - n)
  | b n, b m => num (m - n)
  | a n, b m => num (m + 1 - n)
  | b n, a m => num (m + 1 - n)

/-- Definition lemma for `WronskiElem.sub`. -/
theorem sub_def (x y : WronskiElem) :
    sub x y =
      match x, y with
      | num n, num m => num (n - m)
      | num _, a _ => num 0
      | num _, b _ => num 0
      | a n, num m => a (n + m)
      | b n, num m => b (n + m)
      | a n, a m => num (m - n)
      | b n, b m => num (m - n)
      | a n, b m => num (m + 1 - n)
      | b n, a m => num (m + 1 - n) := by
  cases x <;> cases y <;> rfl

instance instZero : Zero WronskiElem := ⟨num 0⟩

instance instLE : LE WronskiElem := ⟨fun x y ↦ sub x y = num 0⟩

theorem bck1 (x y z : WronskiElem) :
    sub (sub (sub x y) (sub x z)) (sub z y) = num 0 := by
  cases x <;> cases y <;> cases z <;> simp only [sub, num.injEq] <;> omega

theorem bck2 (x y : WronskiElem) :
    sub (sub x (sub x y)) y = num 0 := by
  cases x <;> cases y <;> simp only [sub, num.injEq] <;> omega

theorem bck3 (x : WronskiElem) : sub x x = num 0 := by
  cases x <;> simp only [sub, Nat.sub_self]

theorem bck4 (x : WronskiElem) : sub (num 0) x = num 0 := by
  cases x <;> simp only [sub, Nat.zero_sub]

theorem bck5 {x y : WronskiElem} (hxy : sub x y = num 0) (hyx : sub y x = num 0) :
    x = y := by
  cases x <;> cases y <;>
    simp only [sub, num.injEq, a.injEq, b.injEq, reduceCtorEq] at hxy hyx ⊢ <;> omega

/-- Wroński's 3-sorted algebra $\mathbf{U}$ is a subtractive BCK-algebra. -/
instance instSubtractiveBCKAlgebra : SubtractiveBCKAlgebra WronskiElem where
  bckSub := sub
  bckSub_trans x y z := bck1 x y z
  bckSub_bckSub_self x y := bck2 x y
  bckSub_self := bck3
  zero_bckSub := bck4
  bckSub_antisymm hxy hyx := bck5 hxy hyx
  le_iff_bckSub_eq_zero _ _ := Iff.rfl

@[simp]
theorem zero_eq_num_zero : (0 : WronskiElem) = num 0 := rfl

@[simp]
theorem bckSub_eq_sub (x y : WronskiElem) : bckSub x y = sub x y := rfl

/-- Explicit v3 commutator formula in Wroński's algebra $\mathbf{U}$
(`Nilpotent_BCK-algebras__draft_2_.tex:804`):
$[a_n, b_m] = 0$ if $n < m$, $1$ if $n = m$, and $2$ if $n > m$. -/
theorem pseudoComm_a_b (n m : ℕ) :
    pseudoComm (a n) (b m) = if n < m then num 0 else if n = m then num 1 else num 2 := by
  simp only [pseudoComm_def, paperMeet_def, bckSub_eq_sub, sub]
  split_ifs <;> exact congrArg num (by omega)

/-- Explicit v3 commutator formula in Wroński's algebra $\mathbf{U}$
(`Nilpotent_BCK-algebras__draft_2_.tex:804`):
$[b_n, a_m] = 0$ if $n < m$, $1$ if $n = m$, and $2$ if $n > m$. -/
theorem pseudoComm_b_a (n m : ℕ) :
    pseudoComm (b n) (a m) = if n < m then num 0 else if n = m then num 1 else num 2 := by
  simp only [pseudoComm_def, paperMeet_def, bckSub_eq_sub, sub]
  split_ifs <;> exact congrArg num (by omega)

/-- Every pseudocommutator $[n, y]$ with $n \in N$ on the left vanishes in $\mathbf{U}$
(`Nilpotent_BCK-algebras__draft_2_.tex:804`). -/
@[simp]
theorem pseudoComm_num_left (n : ℕ) (y : WronskiElem) : pseudoComm (num n) y = 0 := by
  cases y <;>
    simp only [pseudoComm_def, paperMeet_def, bckSub_eq_sub, sub, zero_eq_num_zero, num.injEq] <;>
    omega

/-- Every pseudocommutator $[x, n]$ with $n \in N$ on the right vanishes in $\mathbf{U}$
(`Nilpotent_BCK-algebras__draft_2_.tex:804`). -/
@[simp]
theorem pseudoComm_num_right (x : WronskiElem) (n : ℕ) : pseudoComm x (num n) = 0 := by
  cases x <;>
    simp only [pseudoComm_def, paperMeet_def, bckSub_eq_sub, sub, zero_eq_num_zero, num.injEq] <;>
    omega

/-- Every pseudocommutator $[a_n, a_m]$ vanishes in $\mathbf{U}$
(`Nilpotent_BCK-algebras__draft_2_.tex:804`). -/
@[simp]
theorem pseudoComm_a_a (n m : ℕ) : pseudoComm (a n) (a m) = 0 := by
  simp only [pseudoComm_def, paperMeet_def, bckSub_eq_sub, sub, zero_eq_num_zero, num.injEq]
  omega

/-- Every pseudocommutator $[b_n, b_m]$ vanishes in $\mathbf{U}$
(`Nilpotent_BCK-algebras__draft_2_.tex:804`). -/
@[simp]
theorem pseudoComm_b_b (n m : ℕ) : pseudoComm (b n) (b m) = 0 := by
  simp only [pseudoComm_def, paperMeet_def, bckSub_eq_sub, sub, zero_eq_num_zero, num.injEq]
  omega

/-- Every pseudocommutator in Wroński's algebra $\mathbf{U}$ lies in $\{0, 1, 2\}$
(`Nilpotent_BCK-algebras__draft_2_.tex:804`). -/
theorem pseudoComm_mem_zero_one_two (x y : WronskiElem) :
    pseudoComm x y = num 0 ∨ pseudoComm x y = num 1 ∨ pseudoComm x y = num 2 := by
  cases x with
  | num n => simp only [pseudoComm_num_left, zero_eq_num_zero, true_or]
  | a n =>
    cases y with
    | num m => simp only [pseudoComm_num_right, zero_eq_num_zero, true_or]
    | a m => simp only [pseudoComm_a_a, zero_eq_num_zero, true_or]
    | b m =>
      rw [pseudoComm_a_b]
      split_ifs <;> simp only [true_or, or_true]
  | b n =>
    cases y with
    | num m => simp only [pseudoComm_num_right, zero_eq_num_zero, true_or]
    | a m =>
      rw [pseudoComm_b_a]
      split_ifs <;> simp only [true_or, or_true]
    | b m => simp only [pseudoComm_b_b, zero_eq_num_zero, true_or]

/-- Every element of $\mathbf{U}' = \mathbf{U}_{(1)}$ belongs to $\{0, 1, 2\}$. -/
theorem mem_derivedSubalgebra_imp {z : WronskiElem} (hz : z ∈ derivedSubalgebra WronskiElem) :
    z = num 0 ∨ z = num 1 ∨ z = num 2 := by
  rw [derivedSubalgebra_def, commSubalgebra_def, BCKSubalgebra.mem_closure_iff] at hz
  induction hz with
  | basic hz =>
    rcases hz with ⟨x, _, y, _, rfl⟩
    exact pseudoComm_mem_zero_one_two x y
  | zero => exact Or.inl rfl
  | bckSub _ _ ihx ihy =>
    rcases ihx with rfl | rfl | rfl <;> rcases ihy with rfl | rfl | rfl <;>
      simp only [bckSub_eq_sub, sub, true_or, or_true]

/-- $[a_0, b_0] = 1 \ne 0$ in $\mathbf{U}$, so $\mathbf{U}$ is not commutative. -/
theorem pseudoComm_a_zero_b_zero : pseudoComm (a 0) (b 0) = num 1 := by
  rw [pseudoComm_a_b, ite_eq_right (by omega), ite_eq_left rfl]

/-- Characterization of the derived subalgebra $\mathbf{U}' = \{0, 1, 2\}$
(`Nilpotent_BCK-algebras__draft_2_.tex:804`). -/
theorem derivedSubalgebra_iff (z : WronskiElem) :
    z ∈ derivedSubalgebra WronskiElem ↔ z = num 0 ∨ z = num 1 ∨ z = num 2 := by
  refine ⟨mem_derivedSubalgebra_imp, ?_⟩
  rintro (rfl | rfl | rfl)
  · exact (derivedSubalgebra WronskiElem).zero_mem
  · rw [derivedSubalgebra_def, commSubalgebra_def]
    exact BCKSubalgebra.subset_closure
      ⟨a 0, Set.mem_univ _, b 0, Set.mem_univ _, pseudoComm_a_zero_b_zero.symm⟩
  · rw [derivedSubalgebra_def, commSubalgebra_def]
    have h2 : pseudoComm (a 1) (b 0) = num 2 := by
      rw [pseudoComm_a_b, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact BCKSubalgebra.subset_closure ⟨a 1, Set.mem_univ _, b 0, Set.mem_univ _, h2.symm⟩

/-- Every pseudocommutator with a left argument in $\{0, 1, 2\}$ vanishes in $\mathbf{U}$. -/
theorem pseudoComm_of_mem_zero_one_two {x : WronskiElem}
    (hx : x = num 0 ∨ x = num 1 ∨ x = num 2) (y : WronskiElem) :
    pseudoComm x y = 0 := by
  rcases hx with rfl | rfl | rfl <;> exact pseudoComm_num_left _ y

/-- $\mathbf{U}_{(2)} = \{0\}$ (`Nilpotent_BCK-algebras__draft_2_.tex:804`). -/
theorem lowerCentralSeries_two : lowerCentralSeries WronskiElem 2 = ⊥ := by
  apply _root_.le_antisymm _ bot_le
  rw [lowerCentralSeries_succ, commSubalgebra_def]
  apply BCKSubalgebra.closure_le
  rintro _ ⟨s, hs, y, _, rfl⟩
  change s ∈ lowerCentralSeries WronskiElem 1 at hs
  rw [lowerCentralSeries_one] at hs
  exact BCKSubalgebra.mem_bot.2 (pseudoComm_of_mem_zero_one_two (mem_derivedSubalgebra_imp hs) y)

/-- Wroński's algebra $\mathbf{U}$ is nilpotent of nilpotence class $2$
(`Nilpotent_BCK-algebras__draft_2_.tex:804`). -/
theorem isNilpotent : IsNilpotent WronskiElem :=
  (isNilpotent_iff_lowerCentralSeries WronskiElem).2 ⟨2, lowerCentralSeries_two⟩

theorem nilpotenceClass_eq_two : nilpotenceClass WronskiElem = 2 := by
  apply Nat.le_antisymm
  · exact (nilpotenceClass_le_of_lowerCentralSeries_eq_bot lowerCentralSeries_two).2
  · by_contra hlt
    have hle1 : nilpotenceClass WronskiElem ≤ 1 := by omega
    have h0 : pseudoComm (a 0) (b 0) = 0 :=
      (nilpotentClass_le_one_iff_forall_pseudoComm WronskiElem).1 ⟨isNilpotent, hle1⟩ (a 0) (b 0)
    rw [pseudoComm_a_zero_b_zero, zero_eq_num_zero] at h0
    nomatch h0

/-- Wroński's 3-class partition $\theta$ on $\mathbf{U}$ (`\cite{wronski83}`):
$N \mapsto 0$, $A \mapsto 1$, $B \mapsto 2$. -/
def sortClass : WronskiElem → Fin 3
  | num _ => 0
  | a _ => 1
  | b _ => 2

theorem sortClass_def (x : WronskiElem) :
    sortClass x = match x with | num _ => 0 | a _ => 1 | b _ => 2 := by
  cases x <;> rfl

@[simp]
theorem sortClass_num (n : ℕ) : sortClass (num n) = 0 := by rfl

@[simp]
theorem sortClass_a (n : ℕ) : sortClass (a n) = 1 := by rfl

@[simp]
theorem sortClass_b (n : ℕ) : sortClass (b n) = 2 := by rfl

/-- Induced quotient operation on the 3 equivalence classes of $\theta$. -/
def quotientSub : Fin 3 → Fin 3 → Fin 3
  | 0, _ => 0
  | 1, 0 => 1
  | 2, 0 => 2
  | _, _ => 0

theorem quotientSub_def (x y : Fin 3) :
    quotientSub x y =
      match x, y with
      | 0, _ => 0
      | 1, 0 => 1
      | 2, 0 => 2
      | _, _ => 0 := by rfl

/-- `sortClass` is a surjective $(2, 0)$-homomorphism from $(\mathbf{U}, \cdot, 0)$ onto
$(\mathrm{Fin}\,3, \mathrm{quotientSub}, 0)$. -/
theorem sortClass_surjective : Function.Surjective sortClass := by
  intro i
  match i with
  | 0 => exact ⟨num 0, by rfl⟩
  | 1 => exact ⟨a 0, by rfl⟩
  | 2 => exact ⟨b 0, by rfl⟩

theorem sortClass_zero : sortClass 0 = 0 := by rfl

theorem sortClass_sub (x y : WronskiElem) :
    sortClass (bckSub x y) = quotientSub (sortClass x) (sortClass y) := by
  cases x <;> cases y <;> rfl

/-- The quotient $(2, 0)$-algebra $(\mathbf{U}/\theta, \mathrm{quotientSub}, 0)$ cannot carry any
`SubtractiveBCKAlgebra` structure extending `quotientSub` and `0`, because `1 · 2 = 0` and
`2 · 1 = 0` while `1 ≠ 2` (violating (BCK5)). -/
theorem not_exists_quotient_subtractiveBCKAlgebra :
    ¬ ∃ (inst : SubtractiveBCKAlgebra (Fin 3)),
      inst.toZero.zero = 0 ∧ ∀ x y : Fin 3, @bckSub (Fin 3) inst x y = quotientSub x y := by
  rintro ⟨inst, hzero, hsub⟩
  have h12 : @bckSub (Fin 3) inst 1 2 = @Zero.zero (Fin 3) inst.toZero := by
    rw [hsub, hzero]; rfl
  have h21 : @bckSub (Fin 3) inst 2 1 = @Zero.zero (Fin 3) inst.toZero := by
    rw [hsub, hzero]; rfl
  have heq : (1 : Fin 3) = 2 :=
    @SubtractiveBCKAlgebra.bckSub_antisymm (Fin 3) inst 1 2 h12 h21
  nomatch heq

end WronskiElem

/-- Theorem 5.4 (forward direction, $c = 1$, `Nilpotent_BCK-algebras__draft_2_.tex:741-746`):
$\mathtt{BCK}_1$ (commutative BCK-algebras) is closed under surjective homomorphic images. -/
theorem isCommutative_of_surjective {A B : Type*} [SubtractiveBCKAlgebra A]
    [SubtractiveBCKAlgebra B] {φ : BCKHom A B} (hφ : Function.Surjective φ)
    (hA : IsCommutative A) :
    IsCommutative B :=
  BCKHom.isCommutative_of_surjective φ hφ hA

/-- Theorem 5.4 (forward direction for $(2, 0)$-magmas, $c = 1$,
`Nilpotent_BCK-algebras__draft_2_.tex:741-746`): Any surjective $(2, 0)$-homomorphic image
$(Q, \cdot_Q, 0_Q)$ of a commutative BCK-algebra $\mathbf{A}$ carries a unique
`SubtractiveBCKAlgebra` structure extending $(0_Q, \cdot_Q)$, and that structure is commutative. -/
theorem exists_commutative_subtractiveBCKAlgebra_of_surjective
    {A : Type*} [SubtractiveBCKAlgebra A] (hA : IsCommutative A)
    {Q : Type*} (qZero : Q) (qSub : Q → Q → Q) (π : A → Q)
    (hπ : Function.Surjective π) (hzero : π 0 = qZero)
    (hsub : ∀ x y, π (bckSub x y) = qSub (π x) (π y)) :
    ∃! inst : SubtractiveBCKAlgebra Q,
      inst.toZero.zero = qZero ∧ (∀ x y, @bckSub Q inst x y = qSub x y) ∧
        @IsCommutative Q inst := by
  have hqzero : ∀ u, qSub u qZero = u := by
    intro u
    rcases hπ u with ⟨a, rfl⟩
    rw [← hzero, ← hsub, SubtractiveBCKAlgebra.bckSub_zero]
  have hqcomm : ∀ u v, qSub u (qSub u v) = qSub v (qSub v u) := by
    intro u v
    rcases hπ u with ⟨a, rfl⟩
    rcases hπ v with ⟨b, rfl⟩
    rw [← hsub, ← hsub, ← hsub, ← hsub, ← bckMeet_def, ← bckMeet_def, hA b a]
  let inst : SubtractiveBCKAlgebra Q :=
    { zero := qZero
      le x y := qSub x y = qZero
      bckSub := qSub
      bckSub_trans x y z := by
        change qSub (qSub (qSub x y) (qSub x z)) (qSub z y) = qZero
        rcases hπ x with ⟨a, rfl⟩
        rcases hπ y with ⟨b, rfl⟩
        rcases hπ z with ⟨c, rfl⟩
        rw [← hsub, ← hsub, ← hsub, ← hsub, ← hsub, SubtractiveBCKAlgebra.bckSub_trans, hzero]
      bckSub_bckSub_self x y := by
        change qSub (qSub x (qSub x y)) y = qZero
        rcases hπ x with ⟨a, rfl⟩
        rcases hπ y with ⟨b, rfl⟩
        rw [← hsub, ← hsub, ← hsub, SubtractiveBCKAlgebra.bckSub_bckSub_self, hzero]
      bckSub_self x := by
        change qSub x x = qZero
        rcases hπ x with ⟨a, rfl⟩
        rw [← hsub, SubtractiveBCKAlgebra.bckSub_self, hzero]
      zero_bckSub x := by
        change qSub qZero x = qZero
        rcases hπ x with ⟨a, rfl⟩
        rw [← hzero, ← hsub, SubtractiveBCKAlgebra.zero_bckSub, hzero]
      bckSub_antisymm {x y} hxy hyx := by
        have hxy' : qSub x y = qZero := hxy
        have hyx' : qSub y x = qZero := hyx
        calc x = qSub x qZero := (hqzero x).symm
          _ = qSub x (qSub x y) := by rw [hxy']
          _ = qSub y (qSub y x) := hqcomm x y
          _ = qSub y qZero := by rw [hyx']
          _ = y := hqzero y
      le_iff_bckSub_eq_zero _ _ := Iff.rfl }
  refine ⟨inst, ⟨rfl, fun _ _ ↦ rfl, fun x y ↦ hqcomm y x⟩, ?_⟩
  rintro inst' ⟨h0', hsub', _⟩
  exact SubtractiveBCKAlgebra.ext h0' hsub'

/-- Theorem 5.4 (non-variety direction, $c \ge 2$,
`Nilpotent_BCK-algebras__draft_2_.tex:748-806`):
For every $c \ge 2$, $\mathtt{BCK}_c$ contains Wroński's algebra $\mathbf{U}$, which admits a
surjective $(2, 0)$-homomorphic image $\mathbf{U}/\theta$ that is not a BCK-algebra. -/
theorem not_closed_under_homImages_nilpotentClassLe {c : ℕ} (hc : 2 ≤ c) :
    (IsNilpotent WronskiElem ∧ nilpotenceClass WronskiElem ≤ c) ∧
      ∃ (Q : Type) (qZero : Q) (qSub : Q → Q → Q) (π : WronskiElem → Q),
        Function.Surjective π ∧ π 0 = qZero ∧
        (∀ x y, π (bckSub x y) = qSub (π x) (π y)) ∧
        ¬ ∃ (inst : SubtractiveBCKAlgebra Q),
          inst.toZero.zero = qZero ∧ ∀ x y, @bckSub Q inst x y = qSub x y :=
  ⟨⟨WronskiElem.isNilpotent, WronskiElem.nilpotenceClass_eq_two ▸ hc⟩,
   Fin 3, 0, WronskiElem.quotientSub, WronskiElem.sortClass,
   WronskiElem.sortClass_surjective, WronskiElem.sortClass_zero, WronskiElem.sortClass_sub,
   WronskiElem.not_exists_quotient_subtractiveBCKAlgebra⟩

/-- Theorem 5.4 (`Nilpotent_BCK-algebras__draft_2_.tex:741-806`): For $c \ge 1$,
$\mathtt{BCK}_c$ is a BCK-variety (equivalently, closed under arbitrary $(2, 0)$-homomorphic
images) if and only if $c = 1$. -/
theorem closedUnderMagmaHomImages_nilpotentClassLe_iff.{u, v} {c : ℕ} (hc : 1 ≤ c) :
    (∀ {A : Type u} [SubtractiveBCKAlgebra A],
      IsNilpotent A ∧ nilpotenceClass A ≤ c →
      ∀ (Q : Type v) (qZero : Q) (qSub : Q → Q → Q) (π : A → Q),
        Function.Surjective π → π 0 = qZero →
        (∀ x y, π (bckSub x y) = qSub (π x) (π y)) →
        ∃ inst : SubtractiveBCKAlgebra Q,
          inst.toZero.zero = qZero ∧ (∀ x y, @bckSub Q inst x y = qSub x y) ∧
          @IsNilpotent Q inst ∧ @nilpotenceClass Q inst ≤ c) ↔ c = 1 := by
  constructor
  · intro hclosed
    by_contra hne1
    have hc2 : 2 ≤ c := by omega
    rcases not_closed_under_homImages_nilpotentClassLe hc2 with
      ⟨hU, Q, qZero, qSub, π, hπ, hzero, hsub, hno⟩
    let instULift : SubtractiveBCKAlgebra (ULift.{u} WronskiElem) :=
      { zero := ⟨0⟩
        le x y := x.down ≤ y.down
        bckSub x y := ⟨bckSub x.down y.down⟩
        bckSub_trans x y z := congrArg ULift.up (SubtractiveBCKAlgebra.bckSub_trans _ _ _)
        bckSub_bckSub_self x y := congrArg ULift.up (SubtractiveBCKAlgebra.bckSub_bckSub_self _ _)
        bckSub_self x := congrArg ULift.up (SubtractiveBCKAlgebra.bckSub_self _)
        zero_bckSub x := congrArg ULift.up (SubtractiveBCKAlgebra.zero_bckSub _)
        bckSub_antisymm hxy hyx := congrArg ULift.up
          (SubtractiveBCKAlgebra.bckSub_antisymm (ULift.up.inj hxy) (ULift.up.inj hyx))
        le_iff_bckSub_eq_zero x y := by
          change x.down ≤ y.down ↔ ULift.up (bckSub x.down y.down) = ULift.up 0
          rw [ULift.up.injEq, SubtractiveBCKAlgebra.le_iff_bckSub_eq_zero] }
    let isoU : BCKHom WronskiElem (ULift.{u} WronskiElem) :=
      { toFun := ULift.up, map_zero' := rfl, map_bckSub' := fun _ _ ↦ rfl }
    have hbijU : Function.Bijective isoU := ⟨fun _ _ h ↦ ULift.up.inj h, fun ⟨x⟩ ↦ ⟨x, rfl⟩⟩
    have hU' : @IsNilpotent (ULift.{u} WronskiElem) instULift ∧
        @nilpotenceClass (ULift.{u} WronskiElem) instULift ≤ c := by
      refine ⟨(isNilpotent_iff_of_bijective isoU hbijU).1 hU.1, ?_⟩
      rw [← nilpotenceClass_eq_of_bijective isoU hbijU hU.1]
      exact hU.2
    let π' : ULift.{u} WronskiElem → ULift.{v} Q := fun x ↦ ⟨π x.down⟩
    have hπ' : Function.Surjective π' := fun ⟨q⟩ ↦
      let ⟨w, hw⟩ := hπ q
      ⟨⟨w⟩, congrArg ULift.up hw⟩
    rcases @hclosed (ULift.{u} WronskiElem) instULift hU' (ULift.{v} Q) ⟨qZero⟩
      (fun x y ↦ ⟨qSub x.down y.down⟩) π' hπ' (congrArg ULift.up hzero)
      (fun x y ↦ congrArg ULift.up (hsub x.down y.down)) with ⟨instQ', h0', hs', _, _⟩
    let instQ : SubtractiveBCKAlgebra Q :=
      { zero := (instQ'.toZero.zero).down
        le x y := @LE.le (ULift.{v} Q) instQ'.toLE ⟨x⟩ ⟨y⟩
        bckSub x y := (@bckSub (ULift.{v} Q) instQ' ⟨x⟩ ⟨y⟩).down
        bckSub_trans x y z :=
          congrArg ULift.down (@SubtractiveBCKAlgebra.bckSub_trans _ instQ' ⟨x⟩ ⟨y⟩ ⟨z⟩)
        bckSub_bckSub_self x y :=
          congrArg ULift.down (@SubtractiveBCKAlgebra.bckSub_bckSub_self _ instQ' ⟨x⟩ ⟨y⟩)
        bckSub_self x := congrArg ULift.down (@SubtractiveBCKAlgebra.bckSub_self _ instQ' ⟨x⟩)
        zero_bckSub x :=
          congrArg ULift.down (@SubtractiveBCKAlgebra.zero_bckSub _ instQ' ⟨x⟩)
        bckSub_antisymm {x y} hxy hyx :=
          congrArg ULift.down
            (@SubtractiveBCKAlgebra.bckSub_antisymm _ instQ' ⟨x⟩ ⟨y⟩ (ULift.ext hxy)
              (ULift.ext hyx))
        le_iff_bckSub_eq_zero x y := by
          change @LE.le (ULift.{v} Q) instQ'.toLE ⟨x⟩ ⟨y⟩ ↔
            (@bckSub (ULift.{v} Q) instQ' ⟨x⟩ ⟨y⟩).down = (instQ'.toZero.zero).down
          rw [@SubtractiveBCKAlgebra.le_iff_bckSub_eq_zero _ instQ' ⟨x⟩ ⟨y⟩]
          exact ⟨congrArg ULift.down, fun h ↦ ULift.ext h⟩ }
    exact hno ⟨instQ, congrArg ULift.down h0', fun x y ↦ congrArg ULift.down (hs' ⟨x⟩ ⟨y⟩)⟩
  · rintro rfl A _ hA Q qZero qSub π hπ hzero hsub
    have hcomm : IsCommutative A := (isCommutative_iff_nilpotenceClass_le_one A).2 hA
    rcases exists_commutative_subtractiveBCKAlgebra_of_surjective hcomm qZero qSub π hπ hzero hsub
      with ⟨inst, ⟨h0, hs, hcommQ⟩, _⟩
    have hnilQ : @IsNilpotent Q inst ∧ @nilpotenceClass Q inst ≤ 1 :=
      (@isCommutative_iff_nilpotenceClass_le_one Q inst).1 hcommQ
    exact ⟨inst, h0, hs, hnilQ.1, hnilQ.2⟩

/-- Boundary case $c = 0$ of Theorem 5.4 (`Nilpotent_BCK-algebras__draft_2_.tex:741-743`):
$\mathtt{BCK}_0$ consists precisely of `Subsingleton` BCK-algebras, and any surjective
$(2, 0)$-homomorphic image of a `BCK_0` algebra is `Subsingleton` and hence in `BCK_0`. -/
theorem closedUnderMagmaHomImages_nilpotentClassLe_zero.{u, v}
    {A : Type u} [SubtractiveBCKAlgebra A]
    (hA : IsNilpotent A ∧ nilpotenceClass A ≤ 0)
    (Q : Type v) (qZero : Q) (qSub : Q → Q → Q) (π : A → Q)
    (hπ : Function.Surjective π) (hzero : π 0 = qZero)
    (hsub : ∀ x y, π (bckSub x y) = qSub (π x) (π y)) :
    ∃ inst : SubtractiveBCKAlgebra Q,
      inst.toZero.zero = qZero ∧ (∀ x y, @bckSub Q inst x y = qSub x y) ∧
      @IsNilpotent Q inst ∧ @nilpotenceClass Q inst ≤ 0 := by
  have hsubA : Subsingleton A := (isNilpotent_and_nilpotenceClass_le_zero_iff A).1 hA
  have hsubQ : Subsingleton Q :=
    ⟨fun x y ↦ by
      rcases hπ x with ⟨a, rfl⟩
      rcases hπ y with ⟨b, rfl⟩
      exact congrArg π (Subsingleton.elim a b)⟩
  have hqeq : ∀ x y : Q, qSub x y = qZero := by
    intro x y
    rcases hπ x with ⟨a, rfl⟩
    rcases hπ y with ⟨b, rfl⟩
    rw [← hsub, Subsingleton.elim (bckSub a b) 0, hzero]
  let inst : SubtractiveBCKAlgebra Q :=
    { zero := qZero
      le _ _ := True
      bckSub := qSub
      bckSub_trans x y z := by
        change qSub (qSub (qSub x y) (qSub x z)) (qSub z y) = qZero
        exact hqeq _ _
      bckSub_bckSub_self x y := by
        change qSub (qSub x (qSub x y)) y = qZero
        exact hqeq _ _
      bckSub_self x := by
        change qSub x x = qZero
        exact hqeq _ _
      zero_bckSub x := by
        change qSub qZero x = qZero
        exact hqeq _ _
      bckSub_antisymm {_ _} _ _ := Subsingleton.elim _ _
      le_iff_bckSub_eq_zero x y := by
        change True ↔ qSub x y = qZero
        exact ⟨fun _ ↦ hqeq x y, fun _ ↦ trivial⟩ }
  have hnilQ : @IsNilpotent Q inst ∧ @nilpotenceClass Q inst ≤ 0 :=
    (@isNilpotent_and_nilpotenceClass_le_zero_iff Q inst).2 hsubQ
  exact ⟨inst, rfl, fun _ _ ↦ rfl, hnilQ.1, hnilQ.2⟩

/-- Full classification across all $c \in \mathbb{N}$ for Theorem 5.4
(`Nilpotent_BCK-algebras__draft_2_.tex:741-806`): $\mathtt{BCK}_c$ is a BCK-variety
(closed under arbitrary surjective $(2, 0)$-homomorphic images) if and only if $c = 0$ or
$c = 1$. -/
theorem closedUnderMagmaHomImages_nilpotentClassLe_iff_all.{u, v} (c : ℕ) :
    (∀ {A : Type u} [SubtractiveBCKAlgebra A],
      IsNilpotent A ∧ nilpotenceClass A ≤ c →
      ∀ (Q : Type v) (qZero : Q) (qSub : Q → Q → Q) (π : A → Q),
        Function.Surjective π → π 0 = qZero →
        (∀ x y, π (bckSub x y) = qSub (π x) (π y)) →
        ∃ inst : SubtractiveBCKAlgebra Q,
          inst.toZero.zero = qZero ∧ (∀ x y, @bckSub Q inst x y = qSub x y) ∧
          @IsNilpotent Q inst ∧ @nilpotenceClass Q inst ≤ c) ↔ c = 0 ∨ c = 1 := by
  cases c with
  | zero =>
    refine ⟨fun _ ↦ Or.inl rfl, fun _ A _ hA Q qZero qSub π hπ hzero hsub ↦
      closedUnderMagmaHomImages_nilpotentClassLe_zero hA Q qZero qSub π hπ hzero hsub⟩
  | succ k =>
    simpa only [Nat.succ_ne_zero, false_or] using
      closedUnderMagmaHomImages_nilpotentClassLe_iff.{u, v} (Nat.succ_pos k)

end VarietyAndWronski

section QuasivarietyAndPseudovariety

/-- Subalgebra closure of $\mathtt{BCK}_c$: every subalgebra of a nilpotent BCK-algebra of
class at most $c$ is nilpotent of class at most $c$. -/
theorem BCKSubalgebra.isNilpotent_and_nilpotenceClass_le {A : Type*} [SubtractiveBCKAlgebra A]
    {c : ℕ} (S : BCKSubalgebra A) (h : IsNilpotent A ∧ nilpotenceClass A ≤ c) :
    IsNilpotent S ∧ nilpotenceClass S ≤ c :=
  ⟨BCKSubalgebra.isNilpotent S h.1, Nat.le_trans (BCKSubalgebra.nilpotenceClass_le S h.1) h.2⟩

/-- Isomorphism (bijective-image) closure of $\mathtt{BCK}_c$: if $\varphi : \mathbf{A} \to
\mathbf{B}$ is a bijective BCK-homomorphism and $\mathbf{A} \in \mathtt{BCK}_c$, then
$\mathbf{B} \in \mathtt{BCK}_c$. -/
theorem isNilpotent_and_nilpotenceClass_le_of_bijective {A B : Type*} [SubtractiveBCKAlgebra A]
    [SubtractiveBCKAlgebra B] {c : ℕ} (φ : BCKHom A B) (hφ : Function.Bijective φ)
    (h : IsNilpotent A ∧ nilpotenceClass A ≤ c) :
    IsNilpotent B ∧ nilpotenceClass B ≤ c := by
  refine ⟨(isNilpotent_iff_of_bijective φ hφ).1 h.1, ?_⟩
  rw [← nilpotenceClass_eq_of_bijective φ hφ h.1]
  exact h.2

/-- Coordinatewise projection of the lower central series of an arbitrary direct product:
$(\prod_{i \in I} \mathbf{C}_i)_{(k)}$ projects into $(\mathbf{C}_i)_{(k)}$ for all
$k \in \mathbb{N}$ (`Nilpotent_BCK-algebras__draft_2_.tex:739`). -/
theorem lowerCentralSeries_pi_le.{u, v} {ι : Type u} (C : ι → Type v)
    [∀ i, SubtractiveBCKAlgebra (C i)] (k : ℕ) :
    ∀ f ∈ lowerCentralSeries (∀ i, C i) k, ∀ i : ι, f i ∈ lowerCentralSeries (C i) k := by
  induction k with
  | zero =>
    intro f _ i
    rw [lowerCentralSeries_zero]
    exact BCKSubalgebra.mem_top (f i)
  | succ k ih =>
    intro f hf
    rw [lowerCentralSeries_succ, commSubalgebra_def, BCKSubalgebra.mem_closure_iff] at hf
    induction hf with
    | basic hx =>
      rcases hx with ⟨g, hg, a, _, rfl⟩
      intro i
      rw [Pi.pseudoComm_apply, lowerCentralSeries_succ, commSubalgebra_def]
      exact BCKSubalgebra.subset_closure ⟨g i, ih g hg i, a i, Set.mem_univ _, rfl⟩
    | zero =>
      intro i
      exact (lowerCentralSeries (C i) (k + 1)).zero_mem
    | bckSub _ _ ih₁ ih₂ =>
      intro i
      exact (lowerCentralSeries (C i) (k + 1)).bckSub_mem (ih₁ i) (ih₂ i)

/-- Arbitrary direct product closure of $\mathtt{BCK}_c$
(`Nilpotent_BCK-algebras__draft_2_.tex:739`): for any index type $\iota$ (without finiteness
assumptions), if every factor $\mathbf{C}_i$ is nilpotent of class at most $c$, then
$\prod_{i \in I} \mathbf{C}_i$ is nilpotent of class at most $c$. -/
theorem isNilpotent_and_nilpotenceClass_le_pi.{u, v} {ι : Type u} (C : ι → Type v)
    [∀ i, SubtractiveBCKAlgebra (C i)] {c : ℕ}
    (h : ∀ i, IsNilpotent (C i) ∧ nilpotenceClass (C i) ≤ c) :
    IsNilpotent (∀ i, C i) ∧ nilpotenceClass (∀ i, C i) ≤ c := by
  refine (isNilpotent_and_nilpotenceClass_le_iff c).2 (_root_.le_antisymm ?_ bot_le)
  intro f hf
  rw [SetLike.mem_coe, BCKSubalgebra.mem_bot]
  funext i
  have hfi : f i ∈ lowerCentralSeries (C i) c := lowerCentralSeries_pi_le C c f hf i
  have hbot : lowerCentralSeries (C i) c = ⊥ :=
    (isNilpotent_and_nilpotenceClass_le_iff c).1 (h i)
  rwa [hbot, BCKSubalgebra.mem_bot] at hfi

/-- Subtractive BCK-algebra structure on a reduced product `l.Product C` (`Filter.Product l C`)
defined coordinatewise modulo `Filter.EventuallyEq l` (kept as an explicit `def`, never a global
instance). -/
@[expose, instance_reducible]
def productSubtractiveBCKAlgebra.{u, v} {ι : Type u} (l : Filter ι) (C : ι → Type v)
    [∀ i, SubtractiveBCKAlgebra (C i)] : SubtractiveBCKAlgebra (l.Product C) where
  zero := ((0 : ∀ i, C i) : l.Product C)
  le := Quotient.lift₂ (fun f g ↦ ∀ᶠ i in l, f i ≤ g i) fun f₁ g₁ f₂ g₂ hf hg ↦ propext (by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · filter_upwards [hf, hg, h] with i hfi hgi hi
      rwa [← hfi, ← hgi]
    · filter_upwards [hf, hg, h] with i hfi hgi hi
      rwa [hfi, hgi])
  bckSub := Quotient.map₂ (fun f g i ↦ bckSub (f i) (g i)) fun f₁ f₂ hf g₁ g₂ hg ↦ by
    change ∀ᶠ i in l, bckSub (f₁ i) (g₁ i) = bckSub (f₂ i) (g₂ i)
    filter_upwards [hf, hg] with i hfi hgi
    rw [hfi, hgi]
  bckSub_trans q₁ q₂ q₃ := Quotient.inductionOn₃ q₁ q₂ q₃ fun f g h ↦ Quotient.sound <|
    Filter.Eventually.of_forall fun i ↦ bckSub_trans (f i) (g i) (h i)
  bckSub_bckSub_self q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun f g ↦ Quotient.sound <|
    Filter.Eventually.of_forall fun i ↦ bckSub_bckSub_self (f i) (g i)
  bckSub_self q := Quotient.inductionOn q fun f ↦ Quotient.sound <|
    Filter.Eventually.of_forall fun i ↦ bckSub_self (f i)
  zero_bckSub q := Quotient.inductionOn q fun f ↦ Quotient.sound <|
    Filter.Eventually.of_forall fun i ↦ zero_bckSub (f i)
  bckSub_antisymm {q₁ q₂} := Quotient.inductionOn₂ q₁ q₂ fun f g hfg hgf ↦ by
    have hfg' : ∀ᶠ i in l, bckSub (f i) (g i) = 0 := Quotient.exact hfg
    have hgf' : ∀ᶠ i in l, bckSub (g i) (f i) = 0 := Quotient.exact hgf
    apply Quotient.sound
    filter_upwards [hfg', hgf'] with i h1 h2
    exact bckSub_antisymm h1 h2
  le_iff_bckSub_eq_zero q₁ q₂ := Quotient.inductionOn₂ q₁ q₂ fun f g ↦ by
    change (∀ᶠ i in l, f i ≤ g i) ↔
      (@Quotient.mk _ (Filter.productSetoid l C) (fun i ↦ bckSub (f i) (g i)) : l.Product C) =
        @Quotient.mk _ (Filter.productSetoid l C) (0 : ∀ i, C i)
    rw [@Quotient.eq _ (Filter.productSetoid l C)]
    change (∀ᶠ i in l, f i ≤ g i) ↔ ∀ᶠ i in l, bckSub (f i) (g i) = 0
    exact ⟨fun h ↦ h.mono fun i hi ↦ (le_iff_bckSub_eq_zero _ _).1 hi,
      fun h ↦ h.mono fun i hi ↦ (le_iff_bckSub_eq_zero _ _).2 hi⟩

/-- Equality of coerced elements in a filter product `l.Product C` is eventual equality along
`l`. -/
theorem product_coe_eq_coe.{u, v} {ι : Type u} (l : Filter ι) (C : ι → Type v)
    (f g : ∀ i, C i) :
    (f : l.Product C) = (g : l.Product C) ↔ ∀ᶠ i in l, f i = g i :=
  @Quotient.eq'' _ (Filter.productSetoid l C) f g

/-- Zero element of `productSubtractiveBCKAlgebra l C` is the class of the zero tuple. -/
theorem product_zero.{u, v} {ι : Type u} (l : Filter ι) (C : ι → Type v)
    [∀ i, SubtractiveBCKAlgebra (C i)] :
    @Zero.zero (l.Product C) (productSubtractiveBCKAlgebra l C).toZero =
      ((0 : ∀ i, C i) : l.Product C) :=
  rfl

/-- Subtraction on `productSubtractiveBCKAlgebra l C` is computed coordinatewise. -/
theorem product_bckSub.{u, v} {ι : Type u} (l : Filter ι) (C : ι → Type v)
    [∀ i, SubtractiveBCKAlgebra (C i)] (f g : ∀ i, C i) :
    @bckSub (l.Product C) (productSubtractiveBCKAlgebra l C) (f : l.Product C) (g : l.Product C) =
      ((bckSub f g : ∀ i, C i) : l.Product C) :=
  rfl

/-- Pseudocommutators in `productSubtractiveBCKAlgebra l C` are computed coordinatewise. -/
theorem product_pseudoComm.{u, v} {ι : Type u} (l : Filter ι) (C : ι → Type v)
    [∀ i, SubtractiveBCKAlgebra (C i)] (f g : ∀ i, C i) :
    @pseudoComm (l.Product C) (productSubtractiveBCKAlgebra l C)
        (f : l.Product C) (g : l.Product C) =
      ((pseudoComm f g : ∀ i, C i) : l.Product C) :=
  rfl

/-- Lower central series membership in a reduced product `l.Product C`: every element of
$(l.\mathrm{Product}\,C)_{(k)}$ has a representative $f$ lying coordinatewise in
$(\mathbf{C}_i)_{(k)}$ eventually along $l$. -/
theorem mem_lowerCentralSeries_product.{u, v} {ι : Type u} (l : Filter ι) (C : ι → Type v)
    [∀ i, SubtractiveBCKAlgebra (C i)] (k : ℕ) :
    ∀ q ∈ @lowerCentralSeries (l.Product C) (productSubtractiveBCKAlgebra l C) k,
      ∃ f : ∀ i, C i, (f : l.Product C) = q ∧ ∀ᶠ i in l, f i ∈ lowerCentralSeries (C i) k := by
  induction k with
  | zero =>
    intro q _
    rcases Quotient.exists_rep q with ⟨f, rfl⟩
    refine ⟨f, rfl, Filter.Eventually.of_forall fun i ↦ ?_⟩
    rw [lowerCentralSeries_zero]
    exact BCKSubalgebra.mem_top (f i)
  | succ k ih =>
    intro q hq
    rw [@lowerCentralSeries_succ (l.Product C) (productSubtractiveBCKAlgebra l C),
      @commSubalgebra_def (l.Product C) (productSubtractiveBCKAlgebra l C),
      @BCKSubalgebra.mem_closure_iff (l.Product C) (productSubtractiveBCKAlgebra l C)] at hq
    induction hq with
    | basic hx =>
      rcases hx with ⟨x, hx, y, _, rfl⟩
      rcases ih x hx with ⟨f, hfx, hfmem⟩
      rcases Quotient.exists_rep y with ⟨g, hgy⟩
      refine ⟨pseudoComm f g, ?_, ?_⟩
      · have hfx' : (f : l.Product C) = x := hfx
        have hgy' : (g : l.Product C) = y := hgy
        rw [← hfx', ← hgy']
        exact (product_pseudoComm l C f g).symm
      · filter_upwards [hfmem] with i hfi
        rw [Pi.pseudoComm_apply, lowerCentralSeries_succ, commSubalgebra_def]
        exact BCKSubalgebra.subset_closure ⟨f i, hfi, g i, Set.mem_univ _, rfl⟩
    | zero =>
      refine ⟨0, (product_zero l C).symm, Filter.Eventually.of_forall fun i ↦ ?_⟩
      exact (lowerCentralSeries (C i) (k + 1)).zero_mem
    | bckSub _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨f₁, hf₁eq, hf₁mem⟩
      rcases ih₂ with ⟨f₂, hf₂eq, hf₂mem⟩
      refine ⟨bckSub f₁ f₂, ?_, ?_⟩
      · rw [← hf₁eq, ← hf₂eq]
        exact (product_bckSub l C f₁ f₂).symm
      · filter_upwards [hf₁mem, hf₂mem] with i hi₁ hi₂
        exact (lowerCentralSeries (C i) (k + 1)).bckSub_mem hi₁ hi₂

/-- Reduced product closure of $\mathtt{BCK}_c$ (`Nilpotent_BCK-algebras__draft_2_.tex:739`):
if `C i ∈ BCK_c` eventually along a filter `l`, then the reduced product `l.Product C` lies in
$\mathtt{BCK}_c$. -/
theorem isNilpotent_and_nilpotenceClass_le_product.{u, v} {ι : Type u} (l : Filter ι)
    (C : ι → Type v) [∀ i, SubtractiveBCKAlgebra (C i)] {c : ℕ}
    (h : ∀ᶠ i in l, IsNilpotent (C i) ∧ nilpotenceClass (C i) ≤ c) :
    @IsNilpotent (l.Product C) (productSubtractiveBCKAlgebra l C) ∧
      @nilpotenceClass (l.Product C) (productSubtractiveBCKAlgebra l C) ≤ c := by
  refine (@isNilpotent_and_nilpotenceClass_le_iff (l.Product C)
    (productSubtractiveBCKAlgebra l C) c).2 (_root_.le_antisymm ?_ bot_le)
  intro q hq
  rcases mem_lowerCentralSeries_product l C c q hq with ⟨f, hfq, hfmem⟩
  rw [SetLike.mem_coe, @BCKSubalgebra.mem_bot (l.Product C) (productSubtractiveBCKAlgebra l C)]
  refine hfq.symm.trans ((product_coe_eq_coe l C f 0).2 ?_)
  filter_upwards [h, hfmem] with i hi hfi
  have hbot : lowerCentralSeries (C i) c = ⊥ :=
    (isNilpotent_and_nilpotenceClass_le_iff c).1 hi
  rwa [hbot, BCKSubalgebra.mem_bot] at hfi

/-- Ultraproduct closure of $\mathtt{BCK}_c$ (`Nilpotent_BCK-algebras__draft_2_.tex:739`):
for any ultrafilter `u : Ultrafilter ι` and family `C` of algebras in $\mathtt{BCK}_c$, the
ultraproduct `(u : Filter ι).Product C` lies in $\mathtt{BCK}_c$. -/
theorem isNilpotent_and_nilpotenceClass_le_ultraproduct.{u, v} {ι : Type u}
    (u : Ultrafilter ι) (C : ι → Type v) [∀ i, SubtractiveBCKAlgebra (C i)] {c : ℕ}
    (h : ∀ i, IsNilpotent (C i) ∧ nilpotenceClass (C i) ≤ c) :
    @IsNilpotent ((u : Filter ι).Product C) (productSubtractiveBCKAlgebra (u : Filter ι) C) ∧
      @nilpotenceClass ((u : Filter ι).Product C)
        (productSubtractiveBCKAlgebra (u : Filter ι) C) ≤ c :=
  isNilpotent_and_nilpotenceClass_le_product (u : Filter ι) C (Filter.Eventually.of_forall h)

/-- Full quasivariety closure of $\mathtt{BCK}_c$ (`Nilpotent_BCK-algebras__draft_2_.tex:739`):
for every $c \in \mathbb{N}$, $\mathtt{BCK}_c$ is closed under isomorphisms (bijective
homomorphic images), subalgebras, arbitrary direct products, and ultraproducts. -/
theorem isQuasivariety_nilpotentClassLe.{u, v} (c : ℕ) :
    (∀ {A : Type u} {B : Type v} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
      (φ : BCKHom A B), Function.Bijective φ →
      IsNilpotent A ∧ nilpotenceClass A ≤ c →
      IsNilpotent B ∧ nilpotenceClass B ≤ c) ∧
    (∀ {A : Type v} [SubtractiveBCKAlgebra A] (S : BCKSubalgebra A),
      IsNilpotent A ∧ nilpotenceClass A ≤ c →
      IsNilpotent S ∧ nilpotenceClass S ≤ c) ∧
    (∀ {ι : Type u} (C : ι → Type v) [∀ i, SubtractiveBCKAlgebra (C i)],
      (∀ i, IsNilpotent (C i) ∧ nilpotenceClass (C i) ≤ c) →
      IsNilpotent (∀ i, C i) ∧ nilpotenceClass (∀ i, C i) ≤ c) ∧
    (∀ {ι : Type u} (u : Ultrafilter ι) (C : ι → Type v) [∀ i, SubtractiveBCKAlgebra (C i)],
      (∀ i, IsNilpotent (C i) ∧ nilpotenceClass (C i) ≤ c) →
      @IsNilpotent ((u : Filter ι).Product C)
          (productSubtractiveBCKAlgebra (u : Filter ι) C) ∧
        @nilpotenceClass ((u : Filter ι).Product C)
          (productSubtractiveBCKAlgebra (u : Filter ι) C) ≤ c) :=
  ⟨fun φ hφ h ↦ isNilpotent_and_nilpotenceClass_le_of_bijective φ hφ h,
   fun S h ↦ BCKSubalgebra.isNilpotent_and_nilpotenceClass_le S h,
   fun C _ h ↦ isNilpotent_and_nilpotenceClass_le_pi C h,
   fun u C _ h ↦ isNilpotent_and_nilpotenceClass_le_ultraproduct u C h⟩

/-- Unconditional non-vacuity witness for `isQuasivariety_nilpotentClassLe`: Wroński's algebra
$\mathbf{U}$ (`WronskiElem`) belongs to $\mathtt{BCK}_2$ and is non-commutative. -/
theorem nonVacuity_quasivariety_nilpotentClassLe :
    IsNilpotent WronskiElem ∧ nilpotenceClass WronskiElem ≤ 2 ∧
      ¬ IsCommutative WronskiElem := by
  refine ⟨WronskiElem.isNilpotent, WronskiElem.nilpotenceClass_eq_two ▸ le_rfl, fun hcomm ↦ ?_⟩
  have h0 : pseudoComm (WronskiElem.a 0) (WronskiElem.b 0) = 0 :=
    pseudoComm_eq_zero_of_comm (hcomm (WronskiElem.b 0) (WronskiElem.a 0))
  rw [WronskiElem.pseudoComm_a_zero_b_zero, WronskiElem.zero_eq_num_zero] at h0
  nomatch h0

/-- Full variety characterization for Theorem 5.4 (`Nilpotent_BCK-algebras__draft_2_.tex:741-806`):
for $c \ge 1$, $\mathtt{BCK}_c$ is a variety (closed under subalgebras, arbitrary direct products,
and arbitrary surjective $(2, 0)$-homomorphic images) if and only if $c = 1$. -/
theorem closedUnderVariety_nilpotentClassLe_iff.{u, v} {c : ℕ} (hc : 1 ≤ c) :
    ((∀ {A : Type v} [SubtractiveBCKAlgebra A] (S : BCKSubalgebra A),
        IsNilpotent A ∧ nilpotenceClass A ≤ c → IsNilpotent S ∧ nilpotenceClass S ≤ c) ∧
      (∀ {ι : Type u} (C : ι → Type v) [∀ i, SubtractiveBCKAlgebra (C i)],
        (∀ i, IsNilpotent (C i) ∧ nilpotenceClass (C i) ≤ c) →
        IsNilpotent (∀ i, C i) ∧ nilpotenceClass (∀ i, C i) ≤ c) ∧
      (∀ {A : Type u} [SubtractiveBCKAlgebra A],
        IsNilpotent A ∧ nilpotenceClass A ≤ c →
        ∀ (Q : Type v) (qZero : Q) (qSub : Q → Q → Q) (π : A → Q),
          Function.Surjective π → π 0 = qZero →
          (∀ x y, π (bckSub x y) = qSub (π x) (π y)) →
          ∃ inst : SubtractiveBCKAlgebra Q,
            inst.toZero.zero = qZero ∧ (∀ x y, @bckSub Q inst x y = qSub x y) ∧
            @IsNilpotent Q inst ∧ @nilpotenceClass Q inst ≤ c)) ↔ c = 1 :=
  ⟨fun ⟨_, _, hhom⟩ ↦ (closedUnderMagmaHomImages_nilpotentClassLe_iff.{u, v} hc).1 hhom,
   fun h1 ↦ ⟨fun S h ↦ BCKSubalgebra.isNilpotent_and_nilpotenceClass_le S h,
     fun C _ h ↦ isNilpotent_and_nilpotenceClass_le_pi C h,
     (closedUnderMagmaHomImages_nilpotentClassLe_iff.{u, v} hc).2 h1⟩⟩

/-- Full variety classification across all $c \in \mathbb{N}$ for Theorem 5.4
(`Nilpotent_BCK-algebras__draft_2_.tex:741-806`): $\mathtt{BCK}_c$ is a variety (closed under
subalgebras, arbitrary direct products, and arbitrary surjective $(2, 0)$-homomorphic images) if
and only if $c = 0$ or $c = 1$. -/
theorem isVariety_nilpotentClassLe_iff_all.{u, v} (c : ℕ) :
    ((∀ {A : Type v} [SubtractiveBCKAlgebra A] (S : BCKSubalgebra A),
        IsNilpotent A ∧ nilpotenceClass A ≤ c → IsNilpotent S ∧ nilpotenceClass S ≤ c) ∧
      (∀ {ι : Type u} (C : ι → Type v) [∀ i, SubtractiveBCKAlgebra (C i)],
        (∀ i, IsNilpotent (C i) ∧ nilpotenceClass (C i) ≤ c) →
        IsNilpotent (∀ i, C i) ∧ nilpotenceClass (∀ i, C i) ≤ c) ∧
      (∀ {A : Type u} [SubtractiveBCKAlgebra A],
        IsNilpotent A ∧ nilpotenceClass A ≤ c →
        ∀ (Q : Type v) (qZero : Q) (qSub : Q → Q → Q) (π : A → Q),
          Function.Surjective π → π 0 = qZero →
          (∀ x y, π (bckSub x y) = qSub (π x) (π y)) →
          ∃ inst : SubtractiveBCKAlgebra Q,
            inst.toZero.zero = qZero ∧ (∀ x y, @bckSub Q inst x y = qSub x y) ∧
            @IsNilpotent Q inst ∧ @nilpotenceClass Q inst ≤ c)) ↔ c = 0 ∨ c = 1 :=
  ⟨fun ⟨_, _, hhom⟩ ↦ (closedUnderMagmaHomImages_nilpotentClassLe_iff_all.{u, v} c).1 hhom,
   fun hc ↦ ⟨fun S h ↦ BCKSubalgebra.isNilpotent_and_nilpotenceClass_le S h,
     fun C _ h ↦ isNilpotent_and_nilpotenceClass_le_pi C h,
     (closedUnderMagmaHomImages_nilpotentClassLe_iff_all.{u, v} c).2 hc⟩⟩

/-- Pseudovariety remark (`Nilpotent_BCK-algebras__draft_2_.tex:703`): for any class `P` of
subtractive BCK-algebras closed under subalgebras, finite binary products, and surjective
`BCKHom` images, the subclass `{A | P A ∧ IsNilpotent A}` is closed under subalgebras, finite
binary products, and surjective `BCKHom` images; moreover, if `P` is closed under arbitrary
surjective $(2, 0)$-homomorphic images inside $\mathtt{BCK}$, then so is
`{A | P A ∧ IsNilpotent A}`. -/
theorem variety_nilpotent_isPseudovariety.{u}
    (P : ∀ (X : Type u) [SubtractiveBCKAlgebra X], Prop)
    (hSub : ∀ {A : Type u} [SubtractiveBCKAlgebra A] (S : BCKSubalgebra A),
      P A → P S)
    (hProd : ∀ {A B : Type u} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B],
      P A → P B → P (A × B))
    (hHom : ∀ {A B : Type u} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
      (φ : BCKHom A B), Function.Surjective φ → P A → P B) :
    (∀ {A : Type u} [SubtractiveBCKAlgebra A] (S : BCKSubalgebra A),
      (P A ∧ IsNilpotent A) → P S ∧ IsNilpotent S) ∧
    (∀ {A B : Type u} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B],
      (P A ∧ IsNilpotent A) → (P B ∧ IsNilpotent B) →
      P (A × B) ∧ IsNilpotent (A × B)) ∧
    (∀ {A B : Type u} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
      (φ : BCKHom A B), Function.Surjective φ →
      (P A ∧ IsNilpotent A) → P B ∧ IsNilpotent B) ∧
    ((∀ {A : Type u} [SubtractiveBCKAlgebra A], P A →
        ∀ (Q : Type u) (qZero : Q) (qSub : Q → Q → Q) (π : A → Q),
          Function.Surjective π → π 0 = qZero →
          (∀ x y, π (bckSub x y) = qSub (π x) (π y)) →
          ∃ inst : SubtractiveBCKAlgebra Q,
            inst.toZero.zero = qZero ∧ (∀ x y, @bckSub Q inst x y = qSub x y) ∧ @P Q inst) →
      ∀ {A : Type u} [SubtractiveBCKAlgebra A], (P A ∧ IsNilpotent A) →
        ∀ (Q : Type u) (qZero : Q) (qSub : Q → Q → Q) (π : A → Q),
          Function.Surjective π → π 0 = qZero →
          (∀ x y, π (bckSub x y) = qSub (π x) (π y)) →
          ∃ inst : SubtractiveBCKAlgebra Q,
            inst.toZero.zero = qZero ∧ (∀ x y, @bckSub Q inst x y = qSub x y) ∧
            @P Q inst ∧ @IsNilpotent Q inst) := by
  refine ⟨fun S hA ↦ ⟨hSub S hA.1, BCKSubalgebra.isNilpotent S hA.2⟩,
    fun hA hB ↦ ⟨hProd hA.1 hB.1, (isNilpotent_prod_iff _ _).2 ⟨hA.2, hB.2⟩⟩,
    fun φ hφ hA ↦ ⟨hHom φ hφ hA.1, isNilpotent_of_surjective hφ hA.2⟩,
    fun hMagma A _ hA Q qZero qSub π hπ h0 hsub ↦ ?_⟩
  rcases hMagma hA.1 Q qZero qSub π hπ h0 hsub with ⟨inst, hQ0, hQsub, hPQ⟩
  let φ : @BCKHom A Q _ inst :=
    { toFun := π
      map_zero' := h0.trans hQ0.symm
      map_bckSub' := fun x y ↦ (hsub x y).trans (hQsub _ _).symm }
  exact ⟨inst, hQ0, hQsub, hPQ, @isNilpotent_of_surjective A Q _ inst φ hπ hA.2⟩

/-- Unconditional non-vacuity witness for `variety_nilpotent_isPseudovariety`:
$\mathtt{BCK}_2$ satisfies the subalgebra, binary product, and surjective `BCKHom` hypotheses
(witnessed by the non-commutative algebra `WronskiElem`), and `IsCommutative` satisfies all
four hypotheses including $(2, 0)$-homomorphic images (witnessed by the nontrivial commutative
subalgebra `derivedSubalgebra WronskiElem`). -/
theorem nonVacuity_variety_nilpotent_isPseudovariety :
    let P₂ : ∀ (X : Type) [SubtractiveBCKAlgebra X], Prop :=
      fun X _ ↦ IsNilpotent X ∧ nilpotenceClass X ≤ 2
    let P₁ : ∀ (X : Type) [SubtractiveBCKAlgebra X], Prop :=
      fun X _ ↦ IsCommutative X
    (P₂ WronskiElem ∧ IsNilpotent WronskiElem ∧ ¬ IsCommutative WronskiElem) ∧
    (∀ {A : Type} [SubtractiveBCKAlgebra A] (S : BCKSubalgebra A), P₂ A → P₂ S) ∧
    (∀ {A B : Type} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B],
      P₂ A → P₂ B → P₂ (A × B)) ∧
    (∀ {A B : Type} [SubtractiveBCKAlgebra A] [SubtractiveBCKAlgebra B]
      (φ : BCKHom A B), Function.Surjective φ → P₂ A → P₂ B) ∧
    (P₁ (derivedSubalgebra WronskiElem) ∧ IsNilpotent (derivedSubalgebra WronskiElem) ∧
      Nontrivial (derivedSubalgebra WronskiElem)) ∧
    (∀ {A : Type} [SubtractiveBCKAlgebra A], P₁ A →
      ∀ (Q : Type) (qZero : Q) (qSub : Q → Q → Q) (π : A → Q),
        Function.Surjective π → π 0 = qZero →
        (∀ x y, π (bckSub x y) = qSub (π x) (π y)) →
        ∃ inst : SubtractiveBCKAlgebra Q,
          inst.toZero.zero = qZero ∧ (∀ x y, @bckSub Q inst x y = qSub x y) ∧ @P₁ Q inst) := by
  have hw := nonVacuity_quasivariety_nilpotentClassLe
  refine ⟨⟨⟨hw.1, hw.2.1⟩, hw.1, hw.2.2⟩,
    fun S h ↦ BCKSubalgebra.isNilpotent_and_nilpotenceClass_le S h,
    fun {A B} _ _ hA hB ↦ ⟨(isNilpotent_prod_iff A B).2 ⟨hA.1, hB.1⟩,
      by rw [nilpotenceClass_prod hA.1 hB.1]; exact max_le hA.2 hB.2⟩,
    fun {A B} _ _ φ hφ hA ↦ ⟨isNilpotent_of_surjective hφ hA.1,
      Nat.le_trans (nilpotenceClass_le_of_surjective hφ hA.1) hA.2⟩,
    ?_, fun hA Q qZero qSub π hπ h0 hsub ↦ ?_⟩
  · have hcomm : IsCommutative (derivedSubalgebra WronskiElem) := fun x y ↦ by
      have hxy : pseudoComm x.1 y.1 = 0 :=
        WronskiElem.pseudoComm_of_mem_zero_one_two (WronskiElem.mem_derivedSubalgebra_imp x.2) y.1
      have hyx : pseudoComm y.1 x.1 = 0 :=
        WronskiElem.pseudoComm_of_mem_zero_one_two (WronskiElem.mem_derivedSubalgebra_imp y.2) x.1
      exact Subtype.ext (bckMeet_comm_of_pseudoComm_eq_zero hxy hyx)
    have hnt : Nontrivial (derivedSubalgebra WronskiElem) :=
      ⟨⟨⟨WronskiElem.num 0, (derivedSubalgebra WronskiElem).zero_mem⟩,
        ⟨WronskiElem.num 1, (WronskiElem.derivedSubalgebra_iff _).2 (Or.inr (Or.inl rfl))⟩,
        fun h ↦ by nomatch congrArg Subtype.val h⟩⟩
    exact ⟨hcomm, ((isCommutative_iff_nilpotenceClass_le_one _).1 hcomm).1, hnt⟩
  · rcases exists_commutative_subtractiveBCKAlgebra_of_surjective hA qZero qSub π hπ h0 hsub
      with ⟨inst, hrest, _⟩
    exact ⟨inst, hrest⟩

end QuasivarietyAndPseudovariety

section FiniteNilpotence

attribute [local instance] SubtractiveBCKAlgebra.toPartialOrder

/-- Lemma `\ref{A-M subalg}` (`Nilpotent_BCK-algebras__draft_2_.tex:814-823`): For any
non-trivial BCK-algebra $\mathbf{A}$, the set $\mathbf{A} \setminus M$ of non-maximal elements
forms a subalgebra containing $\mathbf{A}'$. -/
def nonMaximalSubalgebra (A : Type*) [SubtractiveBCKAlgebra A] [Nontrivial A] :
    BCKSubalgebra A where
  carrier := {x : A | ¬ IsMax x}
  zero_mem' hmax := by
    rcases exists_ne (0 : A) with ⟨a, ha⟩
    exact ha (_root_.le_antisymm (hmax (zero_le a)) (zero_le a))
  bckSub_mem' {u v} hu _ hmax :=
    hu fun z huz ↦
      _root_.le_trans (hmax (_root_.le_trans (bckSub_le_self u v) huz)) (bckSub_le_self u v)

@[simp]
theorem mem_nonMaximalSubalgebra {A : Type*} [SubtractiveBCKAlgebra A] [Nontrivial A] {x : A} :
    x ∈ nonMaximalSubalgebra A ↔ ¬ IsMax x := by rfl

/-- Lemma `\ref{A-M subalg}` (second claim, `Nilpotent_BCK-algebras__draft_2_.tex:814-823`):
$\mathbf{A}' \le \mathbf{A} \setminus M$ for every non-trivial subtractive BCK-algebra
$\mathbf{A}$, proved directly from $[x, y] \le x$ and $[x, y] \le y$. -/
theorem derivedSubalgebra_le_nonMaximalSubalgebra (A : Type*) [SubtractiveBCKAlgebra A]
    [Nontrivial A] :
    derivedSubalgebra A ≤ nonMaximalSubalgebra A := by
  rw [derivedSubalgebra_def, commSubalgebra_def]
  apply BCKSubalgebra.closure_le
  rintro _ ⟨x, _, y, _, rfl⟩
  rw [SetLike.mem_coe, mem_nonMaximalSubalgebra]
  intro hmax
  have hlex : pseudoComm x y ≤ x :=
    (le_iff_bckSub_eq_zero _ _).2 (pseudoComm_bckSub_left x y)
  have hley : pseudoComm x y ≤ y :=
    (le_iff_bckSub_eq_zero _ _).2 (pseudoComm_bckSub_right x y)
  have hx : pseudoComm x y = x := _root_.le_antisymm hlex (hmax hlex)
  have hy : pseudoComm x y = y := _root_.le_antisymm hley (hmax hley)
  have hxy : x = y := hx.symm.trans hy
  subst hxy
  rw [pseudoComm_self] at hmax
  exact (mem_nonMaximalSubalgebra.1 (nonMaximalSubalgebra A).zero_mem) hmax

end FiniteNilpotence

end

end Papers.arxiv_2507_08976
