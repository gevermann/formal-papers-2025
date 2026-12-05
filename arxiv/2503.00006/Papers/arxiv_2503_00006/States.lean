module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu, "Classification of
   states on certain orthomodular structures", arXiv:2503.00006,
   https://arxiv.org/abs/2503.00006. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_00006/README.md.
-/

public import Papers.arxiv_2503_00006.DeductiveSystems

/-!
# Types of States on Implicative-Orthomodular Lattices

This module formalizes Section 4 of Lavinia Corina Ciungu's preprint
*Classification of states on certain orthomodular structures* (`arXiv:2503.00006`), introducing
states on implicative involutive BE algebras, five specialized state classes (Jauch-Piron states,
(P)-states, (B)-states, subadditive states, and valuations), their implication hierarchy and
equivalence on implicative-orthomodular lattices, the characterization of $\{0, 1\}$-valuations,
the kernel $\mathrm{Ker}(s)$ of a state and its deductive-system properties, and concrete benchmark
models on `Bool` and the six-element modular ortholattice `ModularM (Fin 2 ⊕ Fin 2)`.

## Main declarations

- `Papers.arxiv_2503_00006.State`, `Papers.arxiv_2503_00006.State.ext`,
  `Papers.arxiv_2503_00006.State.mem_Icc`, `Papers.arxiv_2503_00006.State.nonneg`,
  `Papers.arxiv_2503_00006.State.le_one`, `Papers.arxiv_2503_00006.State.map_one`,
  `Papers.arxiv_2503_00006.State.map_imp_of_leL`, `Papers.arxiv_2503_00006.State.map_zero`,
  `Papers.arxiv_2503_00006.State.map_bCompl`, `Papers.arxiv_2503_00006.State.mono_leL`:
  states on an implicative involutive BE algebra and their basic arithmetic and monotonicity laws.
- `Papers.arxiv_2503_00006.IsJauchPiron`, `Papers.arxiv_2503_00006.IsPState`,
  `Papers.arxiv_2503_00006.IsBState`, `Papers.arxiv_2503_00006.IsSubadditive`,
  `Papers.arxiv_2503_00006.IsValuation`: Jauch-Piron states, (P)-states, (B)-states, subadditive
  states, and valuations.
- `Papers.arxiv_2503_00006.IsValuation.isSubadditive`,
  `Papers.arxiv_2503_00006.IsSubadditive.isPState`,
  `Papers.arxiv_2503_00006.IsPState.isJauchPiron`,
  `Papers.arxiv_2503_00006.IsValuation.isBState`: general implication hierarchy among state
  classes on implicative involutive BE algebras.
- `Papers.arxiv_2503_00006.IsSubadditive.isBState_of_ioml`,
  `Papers.arxiv_2503_00006.IsBState.isValuation_of_ioml`,
  `Papers.arxiv_2503_00006.state_tfae_of_ioml`,
  `Papers.arxiv_2503_00006.IsBState.isPState_of_ioml`: equivalence of valuations, subadditive
  states, and (B)-states on implicative-orthomodular lattices via the Foulis–Holland theorem.
- `Papers.arxiv_2503_00006.IsZeroOneState`,
  `Papers.arxiv_2503_00006.IsZeroOneState.isValuation_iff_isJauchPiron`: $\{0, 1\}$-states
  and equivalence between valuations and Jauch-Piron states for $\{0, 1\}$-states.
- `Papers.arxiv_2503_00006.State.ker`, `Papers.arxiv_2503_00006.State.mem_ker_iff`,
  `Papers.arxiv_2503_00006.State.one_mem_ker`,
  `Papers.arxiv_2503_00006.State.ker_mem_orderDeductiveSystems`,
  `Papers.arxiv_2503_00006.State.ker_mem_qDeductiveSystems_iff`,
  `Papers.arxiv_2503_00006.State.ker_mem_pDeductiveSystems_iff`,
  `Papers.arxiv_2503_00006.State.mem_ker_of_leL`,
  `Papers.arxiv_2503_00006.State.cup_mem_ker_of_leL`,
  `Papers.arxiv_2503_00006.IsPState.cup_mem_ker`,
  `Papers.arxiv_2503_00006.State.ker_satisfiesP1`,
  `Papers.arxiv_2503_00006.IsPState.ker_satisfiesP2`: kernels of states and their closure
  properties as order, q-, and p-deductive systems and properties $(P_1)$ and $(P_2)$.
- `Papers.arxiv_2503_00006.State.boolState`,
  `Papers.arxiv_2503_00006.State.mkMO2`,
  `Papers.arxiv_2503_00006.State.mo2HalfState`,
  `Papers.arxiv_2503_00006.State.mo2PNotSubadditive`,
  `Papers.arxiv_2503_00006.State.mo2ZeroOneNotJP`,
  `Papers.arxiv_2503_00006.State.isValuation_boolState`,
  `Papers.arxiv_2503_00006.State.isZeroOneState_boolState`,
  `Papers.arxiv_2503_00006.State.isValuation_mo2HalfState`,
  `Papers.arxiv_2503_00006.State.not_isZeroOneState_mo2HalfState`,
  `Papers.arxiv_2503_00006.State.isPState_mo2PNotSubadditive`,
  `Papers.arxiv_2503_00006.State.not_isSubadditive_mo2PNotSubadditive`,
  `Papers.arxiv_2503_00006.State.isZeroOneState_mo2ZeroOneNotJP`,
  `Papers.arxiv_2503_00006.State.not_isJauchPiron_mo2ZeroOneNotJP`: concrete witnesses and
  separation examples on `Bool` and `ModularM (Fin 2 ⊕ Fin 2)`.

## Source correspondence

- Definition `\ref{sioml-10}`: `State`, `State.instFunLike`, `State.ext`, `State.mem_Icc`,
  `State.nonneg`, `State.le_one`, `State.map_one`, `State.map_imp_of_leL`.
- Lemma `\ref{sioml-20}`: `State.map_zero`, `State.map_bCompl`, `State.mono_leL`.
- Definition `\ref{sioml-30}`: `IsJauchPiron`, `IsPState`, `IsBState`, `IsSubadditive`,
  `IsValuation`.
- Proposition `\ref{sioml-40}`: `IsValuation.isSubadditive`, `IsSubadditive.isPState`,
  `IsPState.isJauchPiron`, `IsValuation.isBState`.
- Proposition `\ref{sioml-50}`: `IsSubadditive.isBState_of_ioml`.
- Proposition `\ref{sioml-60}`: `IsBState.isValuation_of_ioml`.
- Theorem `\ref{sioml-70}`: `state_tfae_of_ioml`, `IsBState.isPState_of_ioml`.
- Proposition `\ref{sioml-80}`: `IsZeroOneState`, `IsZeroOneState.isValuation_iff_isJauchPiron`.
- Definition `\ref{sioml-90}`: `State.ker`, `State.mem_ker_iff`, `State.one_mem_ker`.
- Proposition `\ref{sioml-100}`: `State.ker_mem_orderDeductiveSystems`,
  `State.ker_mem_qDeductiveSystems_iff`, `State.ker_mem_pDeductiveSystems_iff`.
- Corollary `\ref{sioml-110}`: `State.mem_ker_of_leL`, `State.cup_mem_ker_of_leL`,
  `IsPState.cup_mem_ker`.
- Proposition `\ref{sioml-120}`: `State.ker_satisfiesP1`, `IsPState.ker_satisfiesP2`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_00006

open BEAlgebra BoundedBEAlgebra _root_.InvolutiveBEAlgebra
open ImplicativeInvolutiveBEAlgebra ImplicativeOrthomodularLattice

section StateDefs

/-- A *state* on an implicative involutive BE algebra $X$ is a map $s : X \to [0, 1]$ satisfying
$s(1) = 1$ and $s(x \to y) = s(x^*) + s(y)$ whenever $y \le_L x$. -/
structure State (X : Type*) [ImplicativeInvolutiveBEAlgebra X] where
  /-- Underlying real-valued function of the state. -/
  toFun : X → ℝ
  /-- Range bound: $s(x) \in [0, 1]$ for all $x \in X$. -/
  mem_Icc' : ∀ x : X, toFun x ∈ Set.Icc (0 : ℝ) 1
  /-- Normalization at the top element: $s(1) = 1$. -/
  map_one' : toFun 1 = 1
  /-- Implication additivity on $\le_L$-comparable pairs:
  $y \le_L x \implies s(x \to y) = s(x^*) + s(y)$. -/
  map_imp_of_leL' : ∀ ⦃x y : X⦄, leL y x → toFun (imp x y) = toFun (bCompl x) + toFun y

namespace State

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

/-- Coercion from a `State X` to its underlying function `X → ℝ`. -/
instance instFunLike : FunLike (State X) X ℝ where
  coe := State.toFun
  coe_injective s t h := by
    cases s
    cases t
    congr

/-- Extensionality for states on an implicative involutive BE algebra. -/
@[ext]
theorem ext {s t : State X} (h : ∀ x : X, s x = t x) : s = t :=
  DFunLike.ext s t h

/-- Coercion of `State.mk` to a function. -/
@[simp]
lemma coe_mk (toFun : X → ℝ) (mem_Icc' : ∀ x : X, toFun x ∈ Set.Icc (0 : ℝ) 1)
    (map_one' : toFun 1 = 1)
    (map_imp_of_leL' : ∀ ⦃x y : X⦄, leL y x → toFun (imp x y) = toFun (bCompl x) + toFun y) :
    ((⟨toFun, mem_Icc', map_one', map_imp_of_leL'⟩ : State X) : X → ℝ) = toFun :=
  rfl

/-- Every value of a state lies in $[0, 1]$. -/
lemma mem_Icc (s : State X) (x : X) : s x ∈ Set.Icc (0 : ℝ) 1 :=
  s.mem_Icc' x

/-- Every value of a state is nonnegative: $0 \le s(x)$. -/
lemma nonneg (s : State X) (x : X) : 0 ≤ s x :=
  (s.mem_Icc' x).1

/-- Every value of a state is at most $1$: $s(x) \le 1$. -/
lemma le_one (s : State X) (x : X) : s x ≤ 1 :=
  (s.mem_Icc' x).2

/-- Normalization of a state at $1$: $s(1) = 1$. -/
@[simp]
lemma map_one (s : State X) : s 1 = 1 :=
  s.map_one'

/-- Implication additivity on $\le_L$-ordered pairs:
$y \le_L x \implies s(x \to y) = s(x^*) + s(y)$. -/
lemma map_imp_of_leL (s : State X) {x y : X} (h : leL y x) :
    s (imp x y) = s (bCompl x) + s y :=
  s.map_imp_of_leL' h

/-- Every state vanishes at $0$: $s(0) = 0$. -/
@[simp]
lemma map_zero (s : State X) : s 0 = 0 := by
  have h := s.map_imp_of_leL (leL_refl (0 : X))
  rw [BEAlgebra.imp_self, bCompl_zero, s.map_one] at h
  linarith

/-- Complement rule for a state: $s(x^*) = 1 - s(x)$. -/
lemma map_bCompl (s : State X) (x : X) : s (bCompl x) = 1 - s x := by
  have h := s.map_imp_of_leL (leL_refl x)
  rw [BEAlgebra.imp_self, s.map_one] at h
  linarith

/-- Monotonicity of a state with respect to $\le_L$: $y \le_L x \implies s(y) \le s(x)$. -/
lemma mono_leL (s : State X) {x y : X} (h : leL y x) : s y ≤ s x := by
  have himp := s.map_imp_of_leL h
  have hle := s.le_one (imp x y)
  rw [s.map_bCompl x] at himp
  linarith

end State

end StateDefs

section StateClasses

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

/-- A state $s$ is a *Jauch-Piron state* if $s(x) = 1$ and $s(y) = 0$ imply $s(x \to y) = 0$. -/
def IsJauchPiron (s : State X) : Prop :=
  ∀ ⦃x y : X⦄, s x = 1 → s y = 0 → s (imp x y) = 0

/-- Definitional unfolding of `IsJauchPiron`. -/
lemma isJauchPiron_def (s : State X) :
    IsJauchPiron s = (∀ ⦃x y : X⦄, s x = 1 → s y = 0 → s (imp x y) = 0) :=
  rfl

/-- Characterization of `IsJauchPiron`. -/
lemma isJauchPiron_iff (s : State X) :
    IsJauchPiron s ↔ ∀ ⦃x y : X⦄, s x = 1 → s y = 0 → s (imp x y) = 0 :=
  Iff.rfl

/-- A state $s$ is a *(P)-state* if $s(x) = 1$ implies $s(x \to y) = s(y)$. -/
def IsPState (s : State X) : Prop :=
  ∀ ⦃x y : X⦄, s x = 1 → s (imp x y) = s y

/-- Definitional unfolding of `IsPState`. -/
lemma isPState_def (s : State X) :
    IsPState s = (∀ ⦃x y : X⦄, s x = 1 → s (imp x y) = s y) :=
  rfl

/-- Characterization of `IsPState`. -/
lemma isPState_iff (s : State X) :
    IsPState s ↔ ∀ ⦃x y : X⦄, s x = 1 → s (imp x y) = s y :=
  Iff.rfl

/-- A state $s$ is a *(B)-state* if $x \le y^*$ implies $s(x^* \to y) = s(x) + s(y)$. -/
def IsBState (s : State X) : Prop :=
  ∀ ⦃x y : X⦄, x ≤ bCompl y → s (imp (bCompl x) y) = s x + s y

/-- Definitional unfolding of `IsBState`. -/
lemma isBState_def (s : State X) :
    IsBState s = (∀ ⦃x y : X⦄, x ≤ bCompl y → s (imp (bCompl x) y) = s x + s y) :=
  rfl

/-- Characterization of `IsBState`. -/
lemma isBState_iff (s : State X) :
    IsBState s ↔ ∀ ⦃x y : X⦄, x ≤ bCompl y → s (imp (bCompl x) y) = s x + s y :=
  Iff.rfl

/-- A state $s$ is *subadditive* if $s(x \to y) \le s(x^*) + s(y)$ for all $x, y \in X$. -/
def IsSubadditive (s : State X) : Prop :=
  ∀ x y : X, s (imp x y) ≤ s (bCompl x) + s y

/-- Definitional unfolding of `IsSubadditive`. -/
lemma isSubadditive_def (s : State X) :
    IsSubadditive s = (∀ x y : X, s (imp x y) ≤ s (bCompl x) + s y) :=
  rfl

/-- Characterization of `IsSubadditive`. -/
lemma isSubadditive_iff (s : State X) :
    IsSubadditive s ↔ ∀ x y : X, s (imp x y) ≤ s (bCompl x) + s y :=
  Iff.rfl

/-- A state $s$ is a *valuation* if $s(x \to y) - s(y \to x) = s(y) - s(x)$ for all
$x, y \in X$. -/
def IsValuation (s : State X) : Prop :=
  ∀ x y : X, s (imp x y) - s (imp y x) = s y - s x

/-- Definitional unfolding of `IsValuation`. -/
lemma isValuation_def (s : State X) :
    IsValuation s = (∀ x y : X, s (imp x y) - s (imp y x) = s y - s x) :=
  rfl

/-- Characterization of `IsValuation`. -/
lemma isValuation_iff (s : State X) :
    IsValuation s ↔ ∀ x y : X, s (imp x y) - s (imp y x) = s y - s x :=
  Iff.rfl

/-- Every valuation on an implicative involutive BE algebra is subadditive. -/
theorem IsValuation.isSubadditive {s : State X} (hs : IsValuation s) : IsSubadditive s := by
  intro x y
  have hval := hs x y
  have hle := s.le_one (imp y x)
  have hcomp := s.map_bCompl x
  linarith

/-- Every subadditive state on an implicative involutive BE algebra is a (P)-state. -/
theorem IsSubadditive.isPState {s : State X} (hs : IsSubadditive s) : IsPState s := by
  intro x y hx
  have himp := s.map_imp_of_leL (leL_imp_right y x)
  have hcomp1 := s.map_bCompl (imp x y)
  have hle1 := s.le_one (imp (imp x y) y)
  have hsub := hs x y
  have hcompx := s.map_bCompl x
  linarith

/-- Every (P)-state on an implicative involutive BE algebra is a Jauch-Piron state. -/
theorem IsPState.isJauchPiron {s : State X} (hs : IsPState s) : IsJauchPiron s := by
  intro x y hx hy
  rw [hs hx, hy]

/-- Every valuation on an implicative involutive BE algebra is a (B)-state. -/
theorem IsValuation.isBState {s : State X} (hs : IsValuation s) : IsBState s := by
  intro x y hxy
  have h1 : imp y (bCompl x) = 1 := by
    rw [imp_bCompl_comm]
    exact (le_iff_imp_eq_one x (bCompl y)).1 hxy
  have hs1 : s (imp y (bCompl x)) = 1 := by
    rw [h1, s.map_one]
  have hval := hs (bCompl x) y
  have hcompx := s.map_bCompl x
  linarith

end StateClasses

section IOMLStateEquivalences

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- In an implicative-orthomodular lattice, every subadditive state is a (B)-state. -/
theorem IsSubadditive.isBState_of_ioml {s : State X} (hs : IsSubadditive s) : IsBState s := by
  intro x y hxy
  set z : X := imp (bCompl x) y
  have hxz : leL x z := by
    have h := bCompl_leL_imp (bCompl x) y
    rwa [bCompl_bCompl] at h
  have hyz : leL y z := leL_imp_right y (bCompl x)
  have hzx : leL (bCompl z) (bCompl x) := (leL_iff_bCompl_leL_bCompl x z).1 hxz
  have hzy : leL (bCompl z) (bCompl y) := (leL_iff_bCompl_leL_bCompl y z).1 hyz
  have hczx : Commutes z (bCompl x) :=
    Commutes.bCompl_right (Commutes.symm (Commutes.of_leL (Or.inl hxz)))
  have hczy : Commutes z (bCompl y) :=
    Commutes.bCompl_right (Commutes.symm (Commutes.of_leL (Or.inl hyz)))
  have hfh := ((isDistributiveTriple_iff _ _ _).1
    (foulis_holland (x := bCompl x) (y := bCompl y) (z := z)
      (Or.inr (Or.inr ⟨hczx, hczy⟩)))).1
  have hxy1 : imp x (bCompl y) = 1 := (le_iff_imp_eq_one x (bCompl y)).1 hxy
  rw [bCompl_bCompl, hxy1, one_imp, bCompl_bCompl] at hfh
  have hsub1 : s z ≤ s (bCompl (imp (bCompl x) (bCompl z))) +
      s (bCompl (imp (bCompl y) (bCompl z))) := by
    conv_lhs => rw [hfh]
    exact hs (imp (bCompl x) (bCompl z)) (bCompl (imp (bCompl y) (bCompl z)))
  have himpx : s (imp (bCompl x) (bCompl z)) = s x + s (bCompl z) := by
    rw [s.map_imp_of_leL hzx, bCompl_bCompl]
  have himpy : s (imp (bCompl y) (bCompl z)) = s y + s (bCompl z) := by
    rw [s.map_imp_of_leL hzy, bCompl_bCompl]
  have hc1 := s.map_bCompl (imp (bCompl x) (bCompl z))
  have hc2 := s.map_bCompl (imp (bCompl y) (bCompl z))
  have hcz := s.map_bCompl z
  have hsub2 : s z ≤ s x + s y := by
    have h := hs (bCompl x) y
    rwa [bCompl_bCompl] at h
  linarith

/-- In an implicative-orthomodular lattice, every (B)-state is a valuation. -/
theorem IsBState.isValuation_of_ioml {s : State X} (hs : IsBState s) : IsValuation s := by
  intro x y
  set w : X := imp x y
  set a : X := bCompl (imp x (bCompl w))
  set b : X := bCompl (imp (bCompl y) (bCompl w))
  have hab : a ≤ bCompl b := by
    rw [le_iff_imp_eq_one, bCompl_bCompl]
    calc
      imp (bCompl (imp x (bCompl w))) (imp (bCompl y) (bCompl w))
        = imp (bCompl (imp w (bCompl x))) (imp w y) := by
          rw [imp_bCompl_comm x w, imp_bCompl_comm (bCompl y) w, bCompl_bCompl]
      _ = imp w (imp (bCompl (bCompl x)) (imp w y)) := bCompl_imp_imp w (bCompl x) (imp w y)
      _ = imp w (imp x (imp w y)) := by rw [bCompl_bCompl]
      _ = imp w (imp w (imp x y)) := by rw [imp_left_comm x w y]
      _ = imp w (imp x y) := imp_imp_eq w (imp x y)
      _ = 1 := BEAlgebra.imp_self w
  have hsb : s (imp (bCompl a) b) = s a + s b := hs hab
  have hx : leL (bCompl w) x := by
    have h := bCompl_leL_imp x y
    rw [leL_iff_bCompl_leL_bCompl, bCompl_bCompl] at h
    exact h
  have hy : leL (bCompl w) (bCompl y) :=
    (leL_iff_bCompl_leL_bCompl y w).1 (leL_imp_right y x)
  have hyx : leL (bCompl w) (imp y x) := by
    refine leL_trans hy ?_
    have h := leL_imp_right (bCompl y) (bCompl x)
    rwa [bCompl_imp_bCompl] at h
  have hcxw : Commutes w x := by
    simpa only [bCompl_bCompl] using Commutes.bCompl_left (Commutes.of_leL (Or.inl hx))
  have hcyw : Commutes w (bCompl y) := by
    simpa only [bCompl_bCompl] using Commutes.bCompl_left (Commutes.of_leL (Or.inl hy))
  have hfh := ((isDistributiveTriple_iff _ _ _).1
    (foulis_holland (x := x) (y := bCompl y) (z := w)
      (Or.inr (Or.inr ⟨hcxw, hcyw⟩)))).1
  rw [bCompl_imp_bCompl] at hfh
  have heq : imp (bCompl a) b = bCompl (imp (imp y x) (bCompl w)) := by
    dsimp only [a, b]
    rw [bCompl_bCompl]
    exact hfh.symm
  rw [heq] at hsb
  have himp1 : s (imp (imp y x) (bCompl w)) = s (bCompl (imp y x)) + s (bCompl w) :=
    s.map_imp_of_leL hyx
  have himp2 : s (imp x (bCompl w)) = s (bCompl x) + s (bCompl w) :=
    s.map_imp_of_leL hx
  have himp3 : s (imp (bCompl y) (bCompl w)) = s y + s (bCompl w) := by
    rw [s.map_imp_of_leL hy, bCompl_bCompl]
  have hc0 := s.map_bCompl (imp (imp y x) (bCompl w))
  have hca : s a = 1 - s (imp x (bCompl w)) := s.map_bCompl (imp x (bCompl w))
  have hcb : s b = 1 - s (imp (bCompl y) (bCompl w)) :=
    s.map_bCompl (imp (bCompl y) (bCompl w))
  have hcw := s.map_bCompl w
  have hcx := s.map_bCompl x
  have hcyx := s.map_bCompl (imp y x)
  linarith

/-- In an implicative-orthomodular lattice, being a valuation, being subadditive, and being a
(B)-state are mutually equivalent. -/
theorem state_tfae_of_ioml (s : State X) :
    List.TFAE [IsValuation s, IsSubadditive s, IsBState s] := by
  tfae_have 1 → 2 := IsValuation.isSubadditive
  tfae_have 2 → 3 := IsSubadditive.isBState_of_ioml
  tfae_have 3 → 1 := IsBState.isValuation_of_ioml
  tfae_finish

/-- In an implicative-orthomodular lattice, every (B)-state is a (P)-state. -/
theorem IsBState.isPState_of_ioml {s : State X} (hs : IsBState s) : IsPState s :=
  hs.isValuation_of_ioml.isSubadditive.isPState

end IOMLStateEquivalences

section ZeroOneStates

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

/-- A state $s$ is a *$\{0, 1\}$-state* if $s(x) \in \{0, 1\}$ for every $x \in X$. -/
def IsZeroOneState (s : State X) : Prop :=
  ∀ x : X, s x = 0 ∨ s x = 1

/-- Definitional unfolding of `IsZeroOneState`. -/
lemma isZeroOneState_def (s : State X) :
    IsZeroOneState s = (∀ x : X, s x = 0 ∨ s x = 1) :=
  rfl

/-- Characterization of `IsZeroOneState`. -/
lemma isZeroOneState_iff (s : State X) :
    IsZeroOneState s ↔ ∀ x : X, s x = 0 ∨ s x = 1 :=
  Iff.rfl

private lemma map_imp_eq_one_of_map_eq_one {s : State X} {a b : X} (hb : s b = 1) :
    s (imp a b) = 1 := by
  have hle : s b ≤ s (imp a b) := s.mono_leL (leL_imp_right b a)
  have hle1 : s (imp a b) ≤ 1 := s.le_one (imp a b)
  linarith

private lemma map_imp_eq_one_of_map_eq_zero {s : State X} {a b : X} (ha : s a = 0) :
    s (imp a b) = 1 := by
  have hle : s (bCompl a) ≤ s (imp a b) := s.mono_leL (bCompl_leL_imp a b)
  have hcomp : s (bCompl a) = 1 := by rw [s.map_bCompl a, ha]; norm_num
  have hle1 : s (imp a b) ≤ 1 := s.le_one (imp a b)
  linarith

/-- On a $\{0, 1\}$-state, being a valuation is equivalent to being a Jauch-Piron state. -/
theorem IsZeroOneState.isValuation_iff_isJauchPiron {s : State X} (hs : IsZeroOneState s) :
    IsValuation s ↔ IsJauchPiron s := by
  refine ⟨fun h ↦ h.isSubadditive.isPState.isJauchPiron, fun hjp x y ↦ ?_⟩
  rcases hs x with hx | hx <;> rcases hs y with hy | hy
  · rw [map_imp_eq_one_of_map_eq_zero hx, map_imp_eq_one_of_map_eq_zero hy, hx, hy]
    norm_num
  · rw [map_imp_eq_one_of_map_eq_one hy, hjp hy hx, hx, hy]
  · rw [hjp hx hy, map_imp_eq_one_of_map_eq_one hx, hx, hy]
  · rw [map_imp_eq_one_of_map_eq_one hy, map_imp_eq_one_of_map_eq_one hx, hx, hy]

end ZeroOneStates

section StateKernels

namespace State

variable {X : Type*} [ImplicativeInvolutiveBEAlgebra X]

/-- The *kernel* of a state $s$ is $\mathrm{Ker}(s) = \{x \in X \mid s(x) = 1\}$. -/
def ker (s : State X) : Set X :=
  {x | s x = 1}

/-- Definitional unfolding of `State.ker`. -/
lemma ker_def (s : State X) : s.ker = {x | s x = 1} :=
  rfl

/-- Membership characterization for the kernel of a state:
$x \in \mathrm{Ker}(s) \iff s(x) = 1$. -/
@[simp]
lemma mem_ker_iff (s : State X) (x : X) : x ∈ s.ker ↔ s x = 1 :=
  Iff.rfl

/-- The top element $1$ belongs to the kernel of every state. -/
lemma one_mem_ker (s : State X) : (1 : X) ∈ s.ker :=
  s.map_one

/-- The kernel of every state is an order deductive system. -/
theorem ker_mem_orderDeductiveSystems (s : State X) :
    s.ker ∈ orderDeductiveSystems X := by
  rw [mem_orderDeductiveSystems, isOrderDeductiveSystem_iff, satisfiesF1_iff]
  refine ⟨⟨1, s.one_mem_ker⟩, fun x y hx hxy ↦ ?_⟩
  rw [mem_ker_iff] at hx ⊢
  have hle : s x ≤ s y := s.mono_leL hxy
  have hle1 : s y ≤ 1 := s.le_one y
  linarith

/-- The kernel of a state is a q-deductive system if and only if the state is Jauch-Piron. -/
theorem ker_mem_qDeductiveSystems_iff (s : State X) :
    s.ker ∈ qDeductiveSystems X ↔ IsJauchPiron s := by
  rw [mem_qDeductiveSystems, isQDeductiveSystem_iff, satisfiesF1_iff, satisfiesF2_iff]
  constructor
  · rintro ⟨_, _, hF2⟩ x y hx hy
    have hby : bCompl y ∈ s.ker := by
      rw [mem_ker_iff, s.map_bCompl y, hy]
      norm_num
    have hmem : bCompl (imp x (bCompl (bCompl y))) ∈ s.ker := hF2 hx hby
    rw [bCompl_bCompl, mem_ker_iff, s.map_bCompl] at hmem
    linarith
  · intro hs
    have ho := s.ker_mem_orderDeductiveSystems
    rw [mem_orderDeductiveSystems, isOrderDeductiveSystem_iff, satisfiesF1_iff] at ho
    refine ⟨ho.1, ho.2, fun x y hx hy ↦ ?_⟩
    rw [mem_ker_iff] at hx hy ⊢
    have hby : s (bCompl y) = 0 := by rw [s.map_bCompl y, hy]; norm_num
    have himp : s (imp x (bCompl y)) = 0 := hs hx hby
    rw [s.map_bCompl, himp]
    norm_num

/-- The kernel of a state is a p-deductive system if and only if the state is a (P)-state. -/
theorem ker_mem_pDeductiveSystems_iff (s : State X) :
    s.ker ∈ pDeductiveSystems X ↔ IsPState s := by
  rw [mem_pDeductiveSystems, isPDeductiveSystem_iff, satisfiesF1_iff, satisfiesF2_iff,
    satisfiesF3_iff]
  constructor
  · rintro ⟨_, _, _, hF3⟩ x y hx
    have hmem : cup x y ∈ s.ker := hF3 hx
    rw [mem_ker_iff, cup_def, s.map_imp_of_leL (leL_imp_right y x), s.map_bCompl] at hmem
    linarith
  · intro hs
    have hq := (s.ker_mem_qDeductiveSystems_iff).2 hs.isJauchPiron
    rw [mem_qDeductiveSystems, isQDeductiveSystem_iff, satisfiesF1_iff, satisfiesF2_iff] at hq
    refine ⟨hq.1, hq.2.1, hq.2.2, fun x y hx ↦ ?_⟩
    rw [mem_ker_iff] at hx ⊢
    rw [cup_def, s.map_imp_of_leL (leL_imp_right y x), s.map_bCompl, hs hx]
    ring

/-- If $x \in \mathrm{Ker}(s)$ and $x \le_L y$, then $y$, $x \to y$, and $y \to x$ all belong to
$\mathrm{Ker}(s)$. -/
theorem mem_ker_of_leL (s : State X) {x y : X} (hx : x ∈ s.ker) (hxy : leL x y) :
    y ∈ s.ker ∧ imp x y ∈ s.ker ∧ imp y x ∈ s.ker := by
  have ho := s.ker_mem_orderDeductiveSystems
  rw [mem_orderDeductiveSystems, isOrderDeductiveSystem_iff, satisfiesF1_iff] at ho
  have hy : y ∈ s.ker := ho.2 hx hxy
  exact ⟨hy, ho.2 hy (leL_imp_right y x), ho.2 hx (leL_imp_right x y)⟩

/-- If $x \in \mathrm{Ker}(s)$ and $y \le_L x$, then $x \Cup y \in \mathrm{Ker}(s)$. -/
theorem cup_mem_ker_of_leL (s : State X) {x y : X} (hx : x ∈ s.ker) (hyx : leL y x) :
    cup x y ∈ s.ker := by
  rw [mem_ker_iff] at hx ⊢
  rw [cup_def, s.map_imp_of_leL (leL_imp_right y x), s.map_bCompl, s.map_imp_of_leL hyx,
    s.map_bCompl, hx]
  ring

/-- The kernel of every state satisfies property $(P_1)$. -/
theorem ker_satisfiesP1 (s : State X) : SatisfiesP1 s.ker := by
  rw [satisfiesP1_iff]
  exact fun _ _ hx hyx ↦ s.cup_mem_ker_of_leL hx hyx

end State

/-- If $s$ is a (P)-state and $x \in \mathrm{Ker}(s)$, then $x \Cup y \in \mathrm{Ker}(s)$ for
every $y \in X$. -/
theorem IsPState.cup_mem_ker {X : Type*} [ImplicativeInvolutiveBEAlgebra X]
    {s : State X} (hs : IsPState s) {x y : X} (hx : x ∈ s.ker) : cup x y ∈ s.ker := by
  have hp := (s.ker_mem_pDeductiveSystems_iff).2 hs
  rw [mem_pDeductiveSystems, isPDeductiveSystem_iff, satisfiesF3_iff] at hp
  exact hp.2.2.2 hx

/-- The kernel of every (P)-state satisfies property $(P_2)$. -/
theorem IsPState.ker_satisfiesP2 {X : Type*} [ImplicativeInvolutiveBEAlgebra X]
    {s : State X} (hs : IsPState s) : SatisfiesP2 s.ker := by
  rw [satisfiesP2_iff]
  exact fun _ _ hx ↦ hs.cup_mem_ker hx

end StateKernels

section ConcreteStates

namespace State

/-- Canonical $\{0, 1\}$-valuation on `Bool`. -/
def boolState : State Bool where
  toFun b := if b then 1 else 0
  mem_Icc' b := by cases b <;> norm_num
  map_one' := rfl
  map_imp_of_leL' x y h := by
    cases x <;> cases y
    · simp only [Bool.imp_eq, Bool.bCompl_eq]; norm_num
    · rw [leL_iff, Bool.bCompl_eq, Bool.imp_eq, Bool.bCompl_eq] at h
      exact absurd h (by decide)
    · simp only [Bool.imp_eq, Bool.bCompl_eq]; norm_num
    · simp only [Bool.imp_eq, Bool.bCompl_eq]; norm_num

/-- Evaluation of `boolState`. -/
@[simp]
lemma boolState_apply (b : Bool) :
    boolState b = if b then 1 else 0 :=
  rfl

/-- `boolState` is a $\{0, 1\}$-state. -/
theorem isZeroOneState_boolState : IsZeroOneState boolState := by
  intro b
  cases b <;> simp only [boolState_apply] <;> norm_num

/-- `boolState` is a valuation on `Bool`. -/
theorem isValuation_boolState : IsValuation boolState := by
  intro x y
  cases x <;> cases y <;> simp only [boolState_apply, Bool.imp_eq] <;> norm_num

open scoped MO2IOML

private lemma compl_atom_inl {κ : Type*} (i : κ) :
    (_root_.ModularM.atom (Sum.inl i) : _root_.ModularM (κ ⊕ κ))ᶜ = .atom (.inr i) :=
  rfl

private lemma compl_atom_inr {κ : Type*} (i : κ) :
    (_root_.ModularM.atom (Sum.inr i) : _root_.ModularM (κ ⊕ κ))ᶜ = .atom (.inl i) :=
  rfl

private lemma compl_bot_sum {κ : Type*} :
    (_root_.ModularM.bot : _root_.ModularM (κ ⊕ κ))ᶜ = .top :=
  rfl

private lemma compl_top_sum {κ : Type*} :
    (_root_.ModularM.top : _root_.ModularM (κ ⊕ κ))ᶜ = .bot :=
  rfl

private lemma mo2_one : (1 : _root_.ModularM (Fin 2 ⊕ Fin 2)) = .top :=
  (ComplOrthomodularLattice.toImplicativeOrthomodularLattice_one _).trans _root_.ModularM.top_eq

/-- Construct a state on `ModularM (Fin 2 ⊕ Fin 2)` parameterized by values $v_a, v_b \in [0, 1]$ on
the atoms `ModularM.atom (.inl 0)` and `ModularM.atom (.inl 1)`. -/
def mkMO2 (va vb : ℝ) (hva : va ∈ Set.Icc (0 : ℝ) 1)
    (hvb : vb ∈ Set.Icc (0 : ℝ) 1) : State (_root_.ModularM (Fin 2 ⊕ Fin 2)) where
  toFun x := match x with
    | .bot => 0
    | .atom (.inl i) => if i = 0 then va else vb
    | .atom (.inr i) => if i = 0 then 1 - va else 1 - vb
    | .top => 1
  mem_Icc' x := by
    rcases hva with ⟨ha0, ha1⟩
    rcases hvb with ⟨hb0, hb1⟩
    rcases x with _ | (i | i) | _ <;> dsimp
    · exact ⟨by norm_num, by norm_num⟩
    · split_ifs <;> first | exact ⟨ha0, ha1⟩ | exact ⟨hb0, hb1⟩
    · split_ifs <;> exact ⟨by linarith, by linarith⟩
    · exact ⟨by norm_num, by norm_num⟩
  map_one' := by
    have hone : (1 : _root_.ModularM (Fin 2 ⊕ Fin 2)) = .top :=
      (ComplOrthomodularLattice.toImplicativeOrthomodularLattice_one _).trans
        _root_.ModularM.top_eq
    rw [hone]
  map_imp_of_leL' x y h := by
    have hzero : (0 : _root_.ModularM (Fin 2 ⊕ Fin 2)) = .bot :=
      (ComplOrthomodularLattice.toImplicativeOrthomodularLattice_zero _).trans
        _root_.ModularM.bot_eq
    have hone : (1 : _root_.ModularM (Fin 2 ⊕ Fin 2)) = .top :=
      (ComplOrthomodularLattice.toImplicativeOrthomodularLattice_one _).trans
        _root_.ModularM.top_eq
    have hcases : y = .bot ∨ x = .top ∨ y = x :=
      _root_.ModularM.le_def.1
        ((ComplOrthomodularLattice.toImplicativeOrthomodularLattice_leL _ _ _).1 h)
    rcases hcases with rfl | rfl | hyx
    · conv_lhs => rw [← hzero, ← bCompl_def x]
      dsimp
      ring
    · conv_lhs => rw [← hone, one_imp]
      have hbc : bCompl (_root_.ModularM.top : _root_.ModularM (Fin 2 ⊕ Fin 2)) = .bot := by
        rw [← hone, bCompl_one, hzero]
      rw [hbc]
      dsimp
      ring
    · subst hyx
      rw [BEAlgebra.imp_self, hone,
        ComplOrthomodularLattice.toImplicativeOrthomodularLattice_bCompl]
      rcases y with _ | (i | i) | _
      · rw [compl_bot_sum]; dsimp; ring
      · rw [compl_atom_inl]; dsimp; split_ifs <;> ring
      · rw [compl_atom_inr]; dsimp; split_ifs <;> ring
      · rw [compl_top_sum]; dsimp; ring

/-- Evaluation of `mkMO2`. -/
@[simp]
lemma mkMO2_apply (va vb : ℝ) (hva : va ∈ Set.Icc (0 : ℝ) 1)
    (hvb : vb ∈ Set.Icc (0 : ℝ) 1) (x : _root_.ModularM (Fin 2 ⊕ Fin 2)) :
    mkMO2 va vb hva hvb x = match x with
      | .bot => 0
      | .atom (.inl i) => if i = 0 then va else vb
      | .atom (.inr i) => if i = 0 then 1 - va else 1 - vb
      | .top => 1 := by
  rcases x with _ | (i | i) | _ <;> rfl

private def mo2HalfCode : _root_.ModularM (Fin 2 ⊕ Fin 2) → ℤ
  | .bot => 0
  | .atom _ => 1
  | .top => 2

private def mo2Swap : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2
  | .inl i => .inr i
  | .inr i => .inl i

private lemma mo2Swap_eq_iff (a b : Fin 2 ⊕ Fin 2) : mo2Swap a = b ↔ mo2Swap b = a := by
  cases a <;> cases b <;> dsimp only [mo2Swap] <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] <;> exact eq_comm

private lemma mo2_compl_atom (a : Fin 2 ⊕ Fin 2) :
    (_root_.ModularM.atom a : _root_.ModularM (Fin 2 ⊕ Fin 2))ᶜ = .atom (mo2Swap a) := by
  cases a with
  | inl i => exact compl_atom_inl i
  | inr i => exact compl_atom_inr i

private lemma mo2HalfCode_imp (x y : _root_.ModularM (Fin 2 ⊕ Fin 2)) :
    mo2HalfCode (imp x y) - mo2HalfCode (imp y x) = mo2HalfCode y - mo2HalfCode x := by
  rw [ComplOrthomodularLattice.toImplicativeOrthomodularLattice_imp,
    ComplOrthomodularLattice.toImplicativeOrthomodularLattice_imp]
  cases x with
  | bot =>
    rw [compl_bot_sum, _root_.ModularM.top_sup]
    cases y with
    | bot =>
      rw [compl_bot_sum, _root_.ModularM.top_sup]
      dsimp only [mo2HalfCode]; norm_num
    | atom b =>
      rw [mo2_compl_atom, _root_.ModularM.sup_bot]
      dsimp only [mo2HalfCode]; norm_num
    | top => rw [compl_top_sum, _root_.ModularM.bot_sup]
  | atom a =>
    cases y with
    | bot =>
      rw [mo2_compl_atom, _root_.ModularM.sup_bot,
        compl_bot_sum, _root_.ModularM.top_sup]
      dsimp only [mo2HalfCode]; norm_num
    | atom b =>
      rw [mo2_compl_atom, mo2_compl_atom]
      by_cases hab : mo2Swap a = b
      · have hba : mo2Swap b = a := (mo2Swap_eq_iff a b).1 hab
        rw [hab, hba, sup_idem, sup_idem]
      · have hba : mo2Swap b ≠ a := fun h ↦ hab ((mo2Swap_eq_iff a b).2 h)
        rw [_root_.ModularM.atom_sup_atom_of_ne hab, _root_.ModularM.atom_sup_atom_of_ne hba]
        dsimp only [mo2HalfCode]; norm_num
    | top =>
      rw [mo2_compl_atom, _root_.ModularM.sup_top,
        compl_top_sum, _root_.ModularM.bot_sup]
  | top =>
    rw [compl_top_sum, _root_.ModularM.bot_sup]
    cases y with
    | bot => rw [compl_bot_sum, _root_.ModularM.top_sup]
    | atom b => rw [mo2_compl_atom, _root_.ModularM.sup_top]
    | top => rw [compl_top_sum, _root_.ModularM.bot_sup]

/-- Tracial valuation on the non-Boolean IOML `ModularM (Fin 2 ⊕ Fin 2)` assigning $1/2$ to
every atom. -/
noncomputable def mo2HalfState : State (_root_.ModularM (Fin 2 ⊕ Fin 2)) :=
  mkMO2 (1 / 2) (1 / 2)
    (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩)

/-- Evaluation of `mo2HalfState`. -/
@[simp]
lemma mo2HalfState_apply (x : _root_.ModularM (Fin 2 ⊕ Fin 2)) :
    mo2HalfState x = match x with
      | .bot => 0
      | .atom _ => 1 / 2
      | .top => 1 := by
  rcases x with _ | (i | i) | _ <;> simp only [mo2HalfState, mkMO2_apply]
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num

private lemma mo2HalfState_eq_code (x : _root_.ModularM (Fin 2 ⊕ Fin 2)) :
    mo2HalfState x = (mo2HalfCode x : ℝ) / 2 := by
  rcases x with _ | _ | _ <;> simp only [mo2HalfState_apply, mo2HalfCode] <;> norm_num

/-- `mo2HalfState` is a valuation on `ModularM (Fin 2 ⊕ Fin 2)`. -/
theorem isValuation_mo2HalfState : IsValuation mo2HalfState := by
  intro x y
  simp only [mo2HalfState_eq_code]
  have h := congrArg (fun k : ℤ ↦ (k : ℝ) / 2) (mo2HalfCode_imp x y)
  push_cast at h
  linarith

/-- `mo2HalfState` is not a $\{0, 1\}$-state. -/
theorem not_isZeroOneState_mo2HalfState : ¬ IsZeroOneState mo2HalfState := by
  intro h
  rcases h (.atom (.inl 0)) with ha | ha <;>
    simp only [mo2HalfState_apply] at ha <;> norm_num at ha

/-- A state on `ModularM (Fin 2 ⊕ Fin 2)` that is a (P)-state without being subadditive. -/
noncomputable def mo2PNotSubadditive : State (_root_.ModularM (Fin 2 ⊕ Fin 2)) :=
  mkMO2 (1 / 3) (1 / 2)
    (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩)

/-- `mo2PNotSubadditive` is a (P)-state on `ModularM (Fin 2 ⊕ Fin 2)`. -/
theorem isPState_mo2PNotSubadditive : IsPState mo2PNotSubadditive := by
  intro x y hx
  rcases x with _ | (i | i) | _
  · simp only [mo2PNotSubadditive, mkMO2_apply] at hx
    norm_num at hx
  · simp only [mo2PNotSubadditive, mkMO2_apply] at hx
    split_ifs at hx <;> norm_num at hx
  · simp only [mo2PNotSubadditive, mkMO2_apply] at hx
    split_ifs at hx <;> norm_num at hx
  · rw [← mo2_one, one_imp]

/-- `mo2PNotSubadditive` is not subadditive. -/
theorem not_isSubadditive_mo2PNotSubadditive : ¬ IsSubadditive mo2PNotSubadditive := by
  intro h
  have hab := h (.atom (.inr 0)) (.atom (.inl 1))
  have himp : imp (_root_.ModularM.atom (Sum.inr (0 : Fin 2)) :
      _root_.ModularM (Fin 2 ⊕ Fin 2)) (.atom (Sum.inl 1)) = .top := by
    rw [ComplOrthomodularLattice.toImplicativeOrthomodularLattice_imp,
      compl_atom_inr]
    exact _root_.ModularM.atom_sup_atom_of_ne (Sum.inl_injective.ne (by decide))
  have hbc : bCompl (_root_.ModularM.atom (Sum.inr (0 : Fin 2)) :
      _root_.ModularM (Fin 2 ⊕ Fin 2)) = .atom (Sum.inl 0) := by
    rw [ComplOrthomodularLattice.toImplicativeOrthomodularLattice_bCompl,
      compl_atom_inr]
  rw [himp, hbc] at hab
  simp only [mo2PNotSubadditive, mkMO2_apply] at hab
  split_ifs at hab with h0 h1
  · exact absurd h1 (by decide)
  · norm_num at hab
  · exact absurd trivial h0
  · exact absurd trivial h0

/-- A $\{0, 1\}$-state on `ModularM (Fin 2 ⊕ Fin 2)` that fails the Jauch-Piron property. -/
def mo2ZeroOneNotJP : State (_root_.ModularM (Fin 2 ⊕ Fin 2)) :=
  mkMO2 1 0
    (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩) (Set.mem_Icc.2 ⟨by norm_num, by norm_num⟩)

/-- `mo2ZeroOneNotJP` is a $\{0, 1\}$-state on `ModularM (Fin 2 ⊕ Fin 2)`. -/
theorem isZeroOneState_mo2ZeroOneNotJP : IsZeroOneState mo2ZeroOneNotJP := by
  intro x
  rcases x with _ | (i | i) | _ <;> simp only [mo2ZeroOneNotJP, mkMO2_apply] <;>
    (try split_ifs) <;> norm_num

/-- `mo2ZeroOneNotJP` is not a Jauch-Piron state. -/
theorem not_isJauchPiron_mo2ZeroOneNotJP : ¬ IsJauchPiron mo2ZeroOneNotJP := by
  intro h
  have ha : mo2ZeroOneNotJP (.atom (.inl 0)) = 1 := by
    simp only [mo2ZeroOneNotJP, mkMO2_apply]
    split_ifs with h0
    · rfl
    · exact absurd trivial h0
  have hb : mo2ZeroOneNotJP (.atom (.inl 1)) = 0 := by
    simp only [mo2ZeroOneNotJP, mkMO2_apply]
    split_ifs with h1
    · exact absurd h1 (by decide)
    · rfl
  have hab := h ha hb
  have himp : imp (_root_.ModularM.atom (Sum.inl (0 : Fin 2)) :
      _root_.ModularM (Fin 2 ⊕ Fin 2)) (.atom (Sum.inl 1)) = .top := by
    rw [ComplOrthomodularLattice.toImplicativeOrthomodularLattice_imp,
      compl_atom_inl]
    exact _root_.ModularM.atom_sup_atom_of_ne (by decide)
  rw [himp] at hab
  simp only [mo2ZeroOneNotJP, mkMO2_apply] at hab
  norm_num at hab

end State

end ConcreteStates

end Papers.arxiv_2503_00006

end
