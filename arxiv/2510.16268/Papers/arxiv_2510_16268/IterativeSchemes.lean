module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Babu G. V. R., Ratna Babu D, Alemayehu
   Negash, "Common Fixed Point Theorems Of Weakly Compatible Maps Satisfying (f,g)-Weakly
   Contractive Condition And Invariant Approximation Results", arXiv:2510.16268,
   https://arxiv.org/abs/2510.16268v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_16268.Defs

/-!
# Modified Mann and Modified Ishikawa Iterative Schemes

Definitions, accessors, equal-map reduction equivalences, and the weighted norm-decay convergence
lemma for two-map and three-map modified Mann and modified Ishikawa iterative schemes
(Definitions 1.11–1.14 of `D_Ratna_Babu.tex`, `arXiv:2510.16268v1`),
together with their repaired alternating-range counterparts.

## Main declarations

- **Two-map schemes (Definitions 1.11–1.12)**: `IsModifiedMann2`, `IsModifiedIshikawa2` and
  `_def`/`_iff`/accessor lemmas.
- **Literal three-map schemes (Definitions 1.13–1.14)**: `IsModifiedMann3`,
  `IsModifiedIshikawa3`, `_def`/`_iff`/accessor lemmas, `isModifiedMann3_self_iff`,
  `isModifiedIshikawa3_self_iff`.
- **Repaired alternating three-map schemes**: `IsAltModifiedMann3`, `IsAltModifiedIshikawa3`,
  `_def`/`_iff`/accessor lemmas, `isAltModifiedMann3_self_iff`, `isAltModifiedIshikawa3_self_iff`.
- **Weighted decay lemma**: `tendsto_zero_of_weight_sub_le`.
-/

public section

namespace Papers.arxiv_2510_16268

open Filter Function Set
open scoped Topology

section IterativeSchemes

variable {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Modified Mann iterative scheme for two self-mappings $T, f : X \to X$:
$y_n = f(x_{n+1}) = (1 - \alpha_n) f(x_n) + \alpha_n T(x_n)$ for all $n \in \mathbb{N}$. -/
def IsModifiedMann2 (T f : X → X) (α : ℕ → ℝ) (x y : ℕ → X) : Prop :=
  ∀ n, y n = f (x (n + 1)) ∧ y n = (1 - α n) • f (x n) + α n • T (x n)

/-- Unfolding identity for `IsModifiedMann2`. -/
lemma isModifiedMann2_def (T f : X → X) (α : ℕ → ℝ) (x y : ℕ → X) :
    IsModifiedMann2 T f α x y =
      (∀ n, y n = f (x (n + 1)) ∧ y n = (1 - α n) • f (x n) + α n • T (x n)) := by
  rfl

/-- Unfolding characterization of `IsModifiedMann2`. -/
@[grind =]
lemma isModifiedMann2_iff {T f : X → X} {α : ℕ → ℝ} {x y : ℕ → X} :
    IsModifiedMann2 T f α x y ↔
      ∀ n, y n = f (x (n + 1)) ∧ y n = (1 - α n) • f (x n) + α n • T (x n) :=
  Iff.rfl

namespace IsModifiedMann2

/-- $y_n = f(x_{n+1})$ for a two-map modified Mann sequence. -/
lemma eq_f_succ {T f : X → X} {α : ℕ → ℝ} {x y : ℕ → X}
    (h : IsModifiedMann2 T f α x y) (n : ℕ) : y n = f (x (n + 1)) :=
  (h n).1

/-- Convex combination step $y_n = (1 - \alpha_n) f(x_n) + \alpha_n T(x_n)$. -/
lemma eq_combo {T f : X → X} {α : ℕ → ℝ} {x y : ℕ → X}
    (h : IsModifiedMann2 T f α x y) (n : ℕ) :
    y n = (1 - α n) • f (x n) + α n • T (x n) :=
  (h n).2

end IsModifiedMann2

/-- Modified Ishikawa iterative scheme for two self-mappings $T, f : X \to X$:
$y_n = f(v_n) = (1 - \beta_n) f(x_n) + \beta_n T(x_n)$ and
$z_n = f(x_{n+1}) = (1 - \alpha_n) f(x_n) + \alpha_n T(v_n)$ for all $n \in \mathbb{N}$. -/
def IsModifiedIshikawa2 (T f : X → X) (α β : ℕ → ℝ) (x y z v : ℕ → X) : Prop :=
  ∀ n,
    y n = f (v n) ∧
    y n = (1 - β n) • f (x n) + β n • T (x n) ∧
    z n = f (x (n + 1)) ∧
    z n = (1 - α n) • f (x n) + α n • T (v n)

/-- Unfolding identity for `IsModifiedIshikawa2`. -/
lemma isModifiedIshikawa2_def (T f : X → X) (α β : ℕ → ℝ) (x y z v : ℕ → X) :
    IsModifiedIshikawa2 T f α β x y z v =
      (∀ n,
        y n = f (v n) ∧
        y n = (1 - β n) • f (x n) + β n • T (x n) ∧
        z n = f (x (n + 1)) ∧
        z n = (1 - α n) • f (x n) + α n • T (v n)) := by
  rfl

/-- Unfolding characterization of `IsModifiedIshikawa2`. -/
@[grind =]
lemma isModifiedIshikawa2_iff {T f : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X} :
    IsModifiedIshikawa2 T f α β x y z v ↔
      ∀ n,
        y n = f (v n) ∧
        y n = (1 - β n) • f (x n) + β n • T (x n) ∧
        z n = f (x (n + 1)) ∧
        z n = (1 - α n) • f (x n) + α n • T (v n) :=
  Iff.rfl

namespace IsModifiedIshikawa2

/-- $y_n = f(v_n)$ for a two-map modified Ishikawa sequence. -/
lemma y_eq_f {T f : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsModifiedIshikawa2 T f α β x y z v) (n : ℕ) : y n = f (v n) :=
  (h n).1

/-- Intermediate convex combination $y_n = (1 - \beta_n) f(x_n) + \beta_n T(x_n)$. -/
lemma y_eq_combo {T f : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsModifiedIshikawa2 T f α β x y z v) (n : ℕ) :
    y n = (1 - β n) • f (x n) + β n • T (x n) :=
  (h n).2.1

/-- $z_n = f(x_{n+1})$ for a two-map modified Ishikawa sequence. -/
lemma z_eq_f_succ {T f : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsModifiedIshikawa2 T f α β x y z v) (n : ℕ) : z n = f (x (n + 1)) :=
  (h n).2.2.1

/-- Outer convex combination $z_n = (1 - \alpha_n) f(x_n) + \alpha_n T(v_n)$. -/
lemma z_eq_combo {T f : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsModifiedIshikawa2 T f α β x y z v) (n : ℕ) :
    z n = (1 - α n) • f (x n) + α n • T (v n) :=
  (h n).2.2.2

end IsModifiedIshikawa2

/-- Modified Mann iterative scheme for three self-mappings $T, f, g : X \to X$:
$y_{2n} = f(x_{2n+1}) = (1 - \alpha_{2n}) f(x_{2n}) + \alpha_{2n} T(x_{2n})$ and
$y_{2n+1} = g(x_{2n+2}) = (1 - \alpha_{2n+1}) g(x_{2n+1}) + \alpha_{2n+1} T(x_{2n+1})$ for all
$n \in \mathbb{N}$. -/
def IsModifiedMann3 (T f g : X → X) (α : ℕ → ℝ) (x y : ℕ → X) : Prop :=
  ∀ n,
    y (2 * n) = f (x (2 * n + 1)) ∧
    y (2 * n) = (1 - α (2 * n)) • f (x (2 * n)) + α (2 * n) • T (x (2 * n)) ∧
    y (2 * n + 1) = g (x (2 * n + 2)) ∧
    y (2 * n + 1) = (1 - α (2 * n + 1)) • g (x (2 * n + 1)) + α (2 * n + 1) • T (x (2 * n + 1))

/-- Unfolding identity for `IsModifiedMann3`. -/
lemma isModifiedMann3_def (T f g : X → X) (α : ℕ → ℝ) (x y : ℕ → X) :
    IsModifiedMann3 T f g α x y =
      (∀ n,
        y (2 * n) = f (x (2 * n + 1)) ∧
        y (2 * n) = (1 - α (2 * n)) • f (x (2 * n)) + α (2 * n) • T (x (2 * n)) ∧
        y (2 * n + 1) = g (x (2 * n + 2)) ∧
        y (2 * n + 1) =
          (1 - α (2 * n + 1)) • g (x (2 * n + 1)) + α (2 * n + 1) • T (x (2 * n + 1))) := by
  rfl

/-- Unfolding characterization of `IsModifiedMann3`. -/
@[grind =]
lemma isModifiedMann3_iff {T f g : X → X} {α : ℕ → ℝ} {x y : ℕ → X} :
    IsModifiedMann3 T f g α x y ↔
      ∀ n,
        y (2 * n) = f (x (2 * n + 1)) ∧
        y (2 * n) = (1 - α (2 * n)) • f (x (2 * n)) + α (2 * n) • T (x (2 * n)) ∧
        y (2 * n + 1) = g (x (2 * n + 2)) ∧
        y (2 * n + 1) =
          (1 - α (2 * n + 1)) • g (x (2 * n + 1)) + α (2 * n + 1) • T (x (2 * n + 1)) :=
  Iff.rfl

namespace IsModifiedMann3

/-- Even-step image relation $y_{2n} = f(x_{2n+1})$. -/
lemma even_eq_f {T f g : X → X} {α : ℕ → ℝ} {x y : ℕ → X}
    (h : IsModifiedMann3 T f g α x y) (n : ℕ) : y (2 * n) = f (x (2 * n + 1)) :=
  (h n).1

/-- Even-step convex combination $y_{2n} = (1 - \alpha_{2n}) f(x_{2n}) + \alpha_{2n} T(x_{2n})$. -/
lemma even_eq_combo {T f g : X → X} {α : ℕ → ℝ} {x y : ℕ → X}
    (h : IsModifiedMann3 T f g α x y) (n : ℕ) :
    y (2 * n) = (1 - α (2 * n)) • f (x (2 * n)) + α (2 * n) • T (x (2 * n)) :=
  (h n).2.1

/-- Odd-step image relation $y_{2n+1} = g(x_{2n+2})$. -/
lemma odd_eq_g {T f g : X → X} {α : ℕ → ℝ} {x y : ℕ → X}
    (h : IsModifiedMann3 T f g α x y) (n : ℕ) : y (2 * n + 1) = g (x (2 * n + 2)) :=
  (h n).2.2.1

/-- Odd-step convex combination
$y_{2n+1} = (1 - \alpha_{2n+1}) g(x_{2n+1}) + \alpha_{2n+1} T(x_{2n+1})$. -/
lemma odd_eq_combo {T f g : X → X} {α : ℕ → ℝ} {x y : ℕ → X}
    (h : IsModifiedMann3 T f g α x y) (n : ℕ) :
    y (2 * n + 1) =
      (1 - α (2 * n + 1)) • g (x (2 * n + 1)) + α (2 * n + 1) • T (x (2 * n + 1)) :=
  (h n).2.2.2

end IsModifiedMann3

/-- Modified Ishikawa iterative scheme for three self-mappings $T, f, g : X \to X$. -/
def IsModifiedIshikawa3 (T f g : X → X) (α β : ℕ → ℝ) (x y z v : ℕ → X) : Prop :=
  ∀ n,
    y (2 * n) = f (v (2 * n)) ∧
    y (2 * n) = (1 - β (2 * n)) • f (x (2 * n)) + β (2 * n) • T (x (2 * n)) ∧
    z (2 * n) = f (x (2 * n + 1)) ∧
    z (2 * n) = (1 - α (2 * n)) • f (x (2 * n)) + α (2 * n) • T (v (2 * n)) ∧
    y (2 * n + 1) = g (v (2 * n + 1)) ∧
    y (2 * n + 1) =
      (1 - β (2 * n + 1)) • g (x (2 * n + 1)) + β (2 * n + 1) • T (x (2 * n + 1)) ∧
    z (2 * n + 1) = g (x (2 * n + 2)) ∧
    z (2 * n + 1) =
      (1 - α (2 * n + 1)) • g (x (2 * n + 1)) + α (2 * n + 1) • T (v (2 * n + 1))

/-- Unfolding identity for `IsModifiedIshikawa3`. -/
lemma isModifiedIshikawa3_def (T f g : X → X) (α β : ℕ → ℝ) (x y z v : ℕ → X) :
    IsModifiedIshikawa3 T f g α β x y z v =
      (∀ n,
        y (2 * n) = f (v (2 * n)) ∧
        y (2 * n) = (1 - β (2 * n)) • f (x (2 * n)) + β (2 * n) • T (x (2 * n)) ∧
        z (2 * n) = f (x (2 * n + 1)) ∧
        z (2 * n) = (1 - α (2 * n)) • f (x (2 * n)) + α (2 * n) • T (v (2 * n)) ∧
        y (2 * n + 1) = g (v (2 * n + 1)) ∧
        y (2 * n + 1) =
          (1 - β (2 * n + 1)) • g (x (2 * n + 1)) + β (2 * n + 1) • T (x (2 * n + 1)) ∧
        z (2 * n + 1) = g (x (2 * n + 2)) ∧
        z (2 * n + 1) =
          (1 - α (2 * n + 1)) • g (x (2 * n + 1)) + α (2 * n + 1) • T (v (2 * n + 1))) := by
  rfl

/-- Unfolding characterization of `IsModifiedIshikawa3`. -/
@[grind =]
lemma isModifiedIshikawa3_iff {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X} :
    IsModifiedIshikawa3 T f g α β x y z v ↔
      ∀ n,
        y (2 * n) = f (v (2 * n)) ∧
        y (2 * n) = (1 - β (2 * n)) • f (x (2 * n)) + β (2 * n) • T (x (2 * n)) ∧
        z (2 * n) = f (x (2 * n + 1)) ∧
        z (2 * n) = (1 - α (2 * n)) • f (x (2 * n)) + α (2 * n) • T (v (2 * n)) ∧
        y (2 * n + 1) = g (v (2 * n + 1)) ∧
        y (2 * n + 1) =
          (1 - β (2 * n + 1)) • g (x (2 * n + 1)) + β (2 * n + 1) • T (x (2 * n + 1)) ∧
        z (2 * n + 1) = g (x (2 * n + 2)) ∧
        z (2 * n + 1) =
          (1 - α (2 * n + 1)) • g (x (2 * n + 1)) + α (2 * n + 1) • T (v (2 * n + 1)) :=
  Iff.rfl

namespace IsModifiedIshikawa3

/-- Even-step intermediate image relation $y_{2n} = f(v_{2n})$. -/
lemma y_even_eq_f {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsModifiedIshikawa3 T f g α β x y z v) (n : ℕ) : y (2 * n) = f (v (2 * n)) :=
  (h n).1

/-- Even-step intermediate convex combination for `IsModifiedIshikawa3`. -/
lemma y_even_eq_combo {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsModifiedIshikawa3 T f g α β x y z v) (n : ℕ) :
    y (2 * n) = (1 - β (2 * n)) • f (x (2 * n)) + β (2 * n) • T (x (2 * n)) :=
  (h n).2.1

/-- Even-step outer image relation $z_{2n} = f(x_{2n+1})$. -/
lemma z_even_eq_f {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsModifiedIshikawa3 T f g α β x y z v) (n : ℕ) : z (2 * n) = f (x (2 * n + 1)) :=
  (h n).2.2.1

/-- Even-step outer convex combination for `IsModifiedIshikawa3`. -/
lemma z_even_eq_combo {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsModifiedIshikawa3 T f g α β x y z v) (n : ℕ) :
    z (2 * n) = (1 - α (2 * n)) • f (x (2 * n)) + α (2 * n) • T (v (2 * n)) :=
  (h n).2.2.2.1

/-- Odd-step intermediate image relation $y_{2n+1} = g(v_{2n+1})$. -/
lemma y_odd_eq_g {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsModifiedIshikawa3 T f g α β x y z v) (n : ℕ) :
    y (2 * n + 1) = g (v (2 * n + 1)) :=
  (h n).2.2.2.2.1

/-- Odd-step intermediate convex combination for `IsModifiedIshikawa3`. -/
lemma y_odd_eq_combo {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsModifiedIshikawa3 T f g α β x y z v) (n : ℕ) :
    y (2 * n + 1) =
      (1 - β (2 * n + 1)) • g (x (2 * n + 1)) + β (2 * n + 1) • T (x (2 * n + 1)) :=
  (h n).2.2.2.2.2.1

/-- Odd-step outer image relation $z_{2n+1} = g(x_{2n+2})$. -/
lemma z_odd_eq_g {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsModifiedIshikawa3 T f g α β x y z v) (n : ℕ) :
    z (2 * n + 1) = g (x (2 * n + 2)) :=
  (h n).2.2.2.2.2.2.1

/-- Odd-step outer convex combination for `IsModifiedIshikawa3`. -/
lemma z_odd_eq_combo {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsModifiedIshikawa3 T f g α β x y z v) (n : ℕ) :
    z (2 * n + 1) =
      (1 - α (2 * n + 1)) • g (x (2 * n + 1)) + α (2 * n + 1) • T (v (2 * n + 1)) :=
  (h n).2.2.2.2.2.2.2

end IsModifiedIshikawa3

/-- Repaired alternating-range modified Mann iterative scheme for $T, f, g : X \to X$:
$y_{2n} = f(x_{2n+1}) = (1 - \alpha_{2n}) g(x_{2n}) + \alpha_{2n} T(x_{2n})$ and
$y_{2n+1} = g(x_{2n+2}) = (1 - \alpha_{2n+1}) f(x_{2n+1}) + \alpha_{2n+1} T(x_{2n+1})$. -/
def IsAltModifiedMann3 (T f g : X → X) (α : ℕ → ℝ) (x y : ℕ → X) : Prop :=
  ∀ n,
    y (2 * n) = f (x (2 * n + 1)) ∧
    y (2 * n) = (1 - α (2 * n)) • g (x (2 * n)) + α (2 * n) • T (x (2 * n)) ∧
    y (2 * n + 1) = g (x (2 * n + 2)) ∧
    y (2 * n + 1) = (1 - α (2 * n + 1)) • f (x (2 * n + 1)) + α (2 * n + 1) • T (x (2 * n + 1))

/-- Unfolding identity for `IsAltModifiedMann3`. -/
lemma isAltModifiedMann3_def (T f g : X → X) (α : ℕ → ℝ) (x y : ℕ → X) :
    IsAltModifiedMann3 T f g α x y =
      (∀ n,
        y (2 * n) = f (x (2 * n + 1)) ∧
        y (2 * n) = (1 - α (2 * n)) • g (x (2 * n)) + α (2 * n) • T (x (2 * n)) ∧
        y (2 * n + 1) = g (x (2 * n + 2)) ∧
        y (2 * n + 1) =
          (1 - α (2 * n + 1)) • f (x (2 * n + 1)) + α (2 * n + 1) • T (x (2 * n + 1))) := by
  rfl

/-- Unfolding characterization of `IsAltModifiedMann3`. -/
@[grind =]
lemma isAltModifiedMann3_iff {T f g : X → X} {α : ℕ → ℝ} {x y : ℕ → X} :
    IsAltModifiedMann3 T f g α x y ↔
      ∀ n,
        y (2 * n) = f (x (2 * n + 1)) ∧
        y (2 * n) = (1 - α (2 * n)) • g (x (2 * n)) + α (2 * n) • T (x (2 * n)) ∧
        y (2 * n + 1) = g (x (2 * n + 2)) ∧
        y (2 * n + 1) =
          (1 - α (2 * n + 1)) • f (x (2 * n + 1)) + α (2 * n + 1) • T (x (2 * n + 1)) :=
  Iff.rfl

namespace IsAltModifiedMann3

/-- Even-step image relation $y_{2n} = f(x_{2n+1})$. -/
lemma even_eq_f {T f g : X → X} {α : ℕ → ℝ} {x y : ℕ → X}
    (h : IsAltModifiedMann3 T f g α x y) (n : ℕ) : y (2 * n) = f (x (2 * n + 1)) :=
  (h n).1

/-- Even-step alternating convex combination
$y_{2n} = (1 - \alpha_{2n}) g(x_{2n}) + \alpha_{2n} T(x_{2n})$. -/
lemma even_eq_combo {T f g : X → X} {α : ℕ → ℝ} {x y : ℕ → X}
    (h : IsAltModifiedMann3 T f g α x y) (n : ℕ) :
    y (2 * n) = (1 - α (2 * n)) • g (x (2 * n)) + α (2 * n) • T (x (2 * n)) :=
  (h n).2.1

/-- Odd-step image relation $y_{2n+1} = g(x_{2n+2})$. -/
lemma odd_eq_g {T f g : X → X} {α : ℕ → ℝ} {x y : ℕ → X}
    (h : IsAltModifiedMann3 T f g α x y) (n : ℕ) : y (2 * n + 1) = g (x (2 * n + 2)) :=
  (h n).2.2.1

/-- Odd-step alternating convex combination
$y_{2n+1} = (1 - \alpha_{2n+1}) f(x_{2n+1}) + \alpha_{2n+1} T(x_{2n+1})$. -/
lemma odd_eq_combo {T f g : X → X} {α : ℕ → ℝ} {x y : ℕ → X}
    (h : IsAltModifiedMann3 T f g α x y) (n : ℕ) :
    y (2 * n + 1) =
      (1 - α (2 * n + 1)) • f (x (2 * n + 1)) + α (2 * n + 1) • T (x (2 * n + 1)) :=
  (h n).2.2.2

end IsAltModifiedMann3

/-- Repaired alternating-range modified Ishikawa iterative scheme for $T, f, g : X \to X$. -/
def IsAltModifiedIshikawa3 (T f g : X → X) (α β : ℕ → ℝ) (x y z v : ℕ → X) : Prop :=
  ∀ n,
    y (2 * n) = f (v (2 * n)) ∧
    y (2 * n) = (1 - β (2 * n)) • g (x (2 * n)) + β (2 * n) • T (x (2 * n)) ∧
    z (2 * n) = f (x (2 * n + 1)) ∧
    z (2 * n) = (1 - α (2 * n)) • g (x (2 * n)) + α (2 * n) • T (v (2 * n)) ∧
    y (2 * n + 1) = g (v (2 * n + 1)) ∧
    y (2 * n + 1) =
      (1 - β (2 * n + 1)) • f (x (2 * n + 1)) + β (2 * n + 1) • T (x (2 * n + 1)) ∧
    z (2 * n + 1) = g (x (2 * n + 2)) ∧
    z (2 * n + 1) =
      (1 - α (2 * n + 1)) • f (x (2 * n + 1)) + α (2 * n + 1) • T (v (2 * n + 1))

/-- Unfolding identity for `IsAltModifiedIshikawa3`. -/
lemma isAltModifiedIshikawa3_def (T f g : X → X) (α β : ℕ → ℝ) (x y z v : ℕ → X) :
    IsAltModifiedIshikawa3 T f g α β x y z v =
      (∀ n,
        y (2 * n) = f (v (2 * n)) ∧
        y (2 * n) = (1 - β (2 * n)) • g (x (2 * n)) + β (2 * n) • T (x (2 * n)) ∧
        z (2 * n) = f (x (2 * n + 1)) ∧
        z (2 * n) = (1 - α (2 * n)) • g (x (2 * n)) + α (2 * n) • T (v (2 * n)) ∧
        y (2 * n + 1) = g (v (2 * n + 1)) ∧
        y (2 * n + 1) =
          (1 - β (2 * n + 1)) • f (x (2 * n + 1)) + β (2 * n + 1) • T (x (2 * n + 1)) ∧
        z (2 * n + 1) = g (x (2 * n + 2)) ∧
        z (2 * n + 1) =
          (1 - α (2 * n + 1)) • f (x (2 * n + 1)) + α (2 * n + 1) • T (v (2 * n + 1))) := by
  rfl

/-- Unfolding characterization of `IsAltModifiedIshikawa3`. -/
@[grind =]
lemma isAltModifiedIshikawa3_iff {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X} :
    IsAltModifiedIshikawa3 T f g α β x y z v ↔
      ∀ n,
        y (2 * n) = f (v (2 * n)) ∧
        y (2 * n) = (1 - β (2 * n)) • g (x (2 * n)) + β (2 * n) • T (x (2 * n)) ∧
        z (2 * n) = f (x (2 * n + 1)) ∧
        z (2 * n) = (1 - α (2 * n)) • g (x (2 * n)) + α (2 * n) • T (v (2 * n)) ∧
        y (2 * n + 1) = g (v (2 * n + 1)) ∧
        y (2 * n + 1) =
          (1 - β (2 * n + 1)) • f (x (2 * n + 1)) + β (2 * n + 1) • T (x (2 * n + 1)) ∧
        z (2 * n + 1) = g (x (2 * n + 2)) ∧
        z (2 * n + 1) =
          (1 - α (2 * n + 1)) • f (x (2 * n + 1)) + α (2 * n + 1) • T (v (2 * n + 1)) :=
  Iff.rfl

namespace IsAltModifiedIshikawa3

/-- Even-step intermediate image relation $y_{2n} = f(v_{2n})$. -/
lemma y_even_eq_f {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsAltModifiedIshikawa3 T f g α β x y z v) (n : ℕ) : y (2 * n) = f (v (2 * n)) :=
  (h n).1

/-- Even-step intermediate alternating convex combination for `IsAltModifiedIshikawa3`. -/
lemma y_even_eq_combo {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsAltModifiedIshikawa3 T f g α β x y z v) (n : ℕ) :
    y (2 * n) = (1 - β (2 * n)) • g (x (2 * n)) + β (2 * n) • T (x (2 * n)) :=
  (h n).2.1

/-- Even-step outer image relation $z_{2n} = f(x_{2n+1})$. -/
lemma z_even_eq_f {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsAltModifiedIshikawa3 T f g α β x y z v) (n : ℕ) : z (2 * n) = f (x (2 * n + 1)) :=
  (h n).2.2.1

/-- Even-step outer alternating convex combination for `IsAltModifiedIshikawa3`. -/
lemma z_even_eq_combo {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsAltModifiedIshikawa3 T f g α β x y z v) (n : ℕ) :
    z (2 * n) = (1 - α (2 * n)) • g (x (2 * n)) + α (2 * n) • T (v (2 * n)) :=
  (h n).2.2.2.1

/-- Odd-step intermediate image relation $y_{2n+1} = g(v_{2n+1})$. -/
lemma y_odd_eq_g {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsAltModifiedIshikawa3 T f g α β x y z v) (n : ℕ) :
    y (2 * n + 1) = g (v (2 * n + 1)) :=
  (h n).2.2.2.2.1

/-- Odd-step intermediate alternating convex combination for `IsAltModifiedIshikawa3`. -/
lemma y_odd_eq_combo {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsAltModifiedIshikawa3 T f g α β x y z v) (n : ℕ) :
    y (2 * n + 1) =
      (1 - β (2 * n + 1)) • f (x (2 * n + 1)) + β (2 * n + 1) • T (x (2 * n + 1)) :=
  (h n).2.2.2.2.2.1

/-- Odd-step outer image relation $z_{2n+1} = g(x_{2n+2})$. -/
lemma z_odd_eq_g {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsAltModifiedIshikawa3 T f g α β x y z v) (n : ℕ) :
    z (2 * n + 1) = g (x (2 * n + 2)) :=
  (h n).2.2.2.2.2.2.1

/-- Odd-step outer alternating convex combination for `IsAltModifiedIshikawa3`. -/
lemma z_odd_eq_combo {T f g : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X}
    (h : IsAltModifiedIshikawa3 T f g α β x y z v) (n : ℕ) :
    z (2 * n + 1) =
      (1 - α (2 * n + 1)) • f (x (2 * n + 1)) + α (2 * n + 1) • T (v (2 * n + 1)) :=
  (h n).2.2.2.2.2.2.2

end IsAltModifiedIshikawa3

/-- When $g = f$, `IsModifiedMann3` reduces to `IsModifiedMann2`. -/
theorem isModifiedMann3_self_iff {T f : X → X} {α : ℕ → ℝ} {x y : ℕ → X} :
    IsModifiedMann3 T f f α x y ↔ IsModifiedMann2 T f α x y := by
  refine ⟨fun h k ↦ ?_, fun h n ↦ ⟨(h (2 * n)).1, (h (2 * n)).2,
    (h (2 * n + 1)).1, (h (2 * n + 1)).2⟩⟩
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show k = 2 * m by omega]
    exact ⟨(h m).1, (h m).2.1⟩
  · rw [hm]
    exact ⟨(h m).2.2.1, (h m).2.2.2⟩

/-- When $g = f$, `IsModifiedIshikawa3` reduces to `IsModifiedIshikawa2`. -/
theorem isModifiedIshikawa3_self_iff {T f : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X} :
    IsModifiedIshikawa3 T f f α β x y z v ↔ IsModifiedIshikawa2 T f α β x y z v := by
  refine ⟨fun h k ↦ ?_, fun h n ↦ ⟨(h (2 * n)).1, (h (2 * n)).2.1, (h (2 * n)).2.2.1,
    (h (2 * n)).2.2.2, (h (2 * n + 1)).1, (h (2 * n + 1)).2.1, (h (2 * n + 1)).2.2.1,
    (h (2 * n + 1)).2.2.2⟩⟩
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show k = 2 * m by omega]
    exact ⟨(h m).1, (h m).2.1, (h m).2.2.1, (h m).2.2.2.1⟩
  · rw [hm]
    exact ⟨(h m).2.2.2.2.1, (h m).2.2.2.2.2.1, (h m).2.2.2.2.2.2.1, (h m).2.2.2.2.2.2.2⟩

/-- When $g = f$, `IsAltModifiedMann3` reduces to `IsModifiedMann2`. -/
theorem isAltModifiedMann3_self_iff {T f : X → X} {α : ℕ → ℝ} {x y : ℕ → X} :
    IsAltModifiedMann3 T f f α x y ↔ IsModifiedMann2 T f α x y := by
  refine ⟨fun h k ↦ ?_, fun h n ↦ ⟨(h (2 * n)).1, (h (2 * n)).2,
    (h (2 * n + 1)).1, (h (2 * n + 1)).2⟩⟩
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show k = 2 * m by omega]
    exact ⟨(h m).1, (h m).2.1⟩
  · rw [hm]
    exact ⟨(h m).2.2.1, (h m).2.2.2⟩

/-- When $g = f$, `IsAltModifiedIshikawa3` reduces to `IsModifiedIshikawa2`. -/
theorem isAltModifiedIshikawa3_self_iff {T f : X → X} {α β : ℕ → ℝ} {x y z v : ℕ → X} :
    IsAltModifiedIshikawa3 T f f α β x y z v ↔ IsModifiedIshikawa2 T f α β x y z v := by
  refine ⟨fun h k ↦ ?_, fun h n ↦ ⟨(h (2 * n)).1, (h (2 * n)).2.1, (h (2 * n)).2.2.1,
    (h (2 * n)).2.2.2, (h (2 * n + 1)).1, (h (2 * n + 1)).2.1, (h (2 * n + 1)).2.2.1,
    (h (2 * n + 1)).2.2.2⟩⟩
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [show k = 2 * m by omega]
    exact ⟨(h m).1, (h m).2.1, (h m).2.2.1, (h m).2.2.2.1⟩
  · rw [hm]
    exact ⟨(h m).2.2.2.2.1, (h m).2.2.2.2.2.1, (h m).2.2.2.2.2.2.1, (h m).2.2.2.2.2.2.2⟩

/-- Weighted convergence to zero for nonnegative sequences satisfying
$d_{n+1} \le d_n - w_n \psi(d_n)$ with $w_n \ge 0$, $\sum_{n=0}^{\infty} w_n = \infty$, and
$\psi \in \Psi$. -/
theorem tendsto_zero_of_weight_sub_le {ψ : ℝ → ℝ}
    (hψ : IsWeakContractionFun ψ) {d w : ℕ → ℝ}
    (hd_nn : ∀ n, 0 ≤ d n) (hw_nn : ∀ n, 0 ≤ w n) (hw_nsum : ¬ Summable w)
    (hd_sub : ∀ n, d (n + 1) ≤ d n - w n * ψ (d n)) :
    Tendsto d atTop (𝓝 0) := by
  have hd_anti : Antitone d := antitone_nat_of_succ_le fun n ↦ by
    have hmul : 0 ≤ w n * ψ (d n) := mul_nonneg (hw_nn n) (hψ.map_nonneg (hd_nn n))
    linarith [hd_sub n]
  have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hd_nn n⟩
  let r : ℝ := ⨅ n, d n
  have htend : Tendsto d atTop (𝓝 r) := tendsto_atTop_ciInf hd_anti hbdd
  have hr_nn : 0 ≤ r := le_ciInf hd_nn
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · rwa [← hr0] at htend
  · exfalso
    have hψr : 0 < ψ r := hψ.map_pos hr_pos
    have hle_sum : ∀ m : ℕ, ∑ k ∈ Finset.range m, w k ≤ d 0 / ψ r := fun m ↦ by
      rw [le_div_iff₀ hψr]
      have hmono : ∀ k, ψ r ≤ ψ (d k) := fun k ↦ hψ.monotoneOn hr_nn (hd_nn k) (ciInf_le hbdd k)
      have hstep : ∀ k, w k * ψ r ≤ d k - d (k + 1) := fun k ↦ by
        have h1 : w k * ψ r ≤ w k * ψ (d k) := mul_le_mul_of_nonneg_left (hmono k) (hw_nn k)
        linarith [hd_sub k]
      calc (∑ k ∈ Finset.range m, w k) * ψ r
          = ∑ k ∈ Finset.range m, w k * ψ r := Finset.sum_mul _ _ _
        _ ≤ ∑ k ∈ Finset.range m, (d k - d (k + 1)) := Finset.sum_le_sum fun k _ ↦ hstep k
        _ = d 0 - d m := Finset.sum_range_sub' d m
        _ ≤ d 0 := sub_le_self _ (hd_nn m)
    exact absurd (summable_of_sum_range_le hw_nn hle_sum) hw_nsum

end IterativeSchemes

end Papers.arxiv_2510_16268
