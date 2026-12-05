module

public import PaperLib.Computability.Automata.MyhillNerode
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orit Davidovich, Shimrit Shtern, Segev
   Wasserkrug, Nimrod Megiddo, "Heuristics for Combinatorial Optimization via Value-based
   Reinforcement Learning: A Unified Framework and Analysis", arXiv:2512.08601 (v1),
   https://arxiv.org/abs/2512.08601v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Discrete Decision Processes and Karp–Held Representation Theory

Formalization of Sections 1.1.2, 3.1.1, and 3.1.2 (plus Appendix A.1, `lem:recursive_additivity`,
`eq:zero_incremental_reward`, and the Karp–Held construction of Theorem `thm:KH`) of
Davidovich–Shtern–Wasserkrug–Megiddo (`arXiv:2512.08601v1`):

- Finite-alphabet word equivalence relations, refinement, right congruences, and finite rank
  (`RelRefines`, `IsRightCongruence`, `HasFiniteRank`), bridged to `Language.NerodeCongruence`.
- `C`-parametrized discrete decision processes (`DDP`), finiteness, depth `d_Π` (`DDP.depth`),
  optimal value (`DDP.optVal`), Nerode equivalence `∼_Π` (`DDP.simPi`), and distinguished classes
  `s_e` (`DDP.stateE`) and `s_∞` (`DDP.stateInfty`), including `DDP.hasFiniteRank_simPi`.
- `C`-parametrized sequential decision processes (`SDP`), recursive transition/reward extension
  (`SDP.transStar`, `SDP.rewardStar`), additivity (`SDP.IsAdditive`), `lem_recursive_additivity`,
  `simLambda`, representation (`SDP.Represents`), the explicit Karp–Held quotient construction
  (`khExtension`, `khIncrReward`, `khSDP`), and Theorem `thm_KH` (with the explicit empty-string
  normalization `[] ∈ Π → ∀ c, g [] c = 0` implied by the paper's `k ≡ 0` convention).
-/

public section

open Set

namespace Papers.arxiv_2512_08601

/-! ### 1. Equivalence Relations, Refinements, and Right Congruences (§1.1.2) -/

section EquivalenceRelations

variable {A : Type*}

/-- An equivalence relation `r₁` refines `r₂` on `X` when `r₁ x y → r₂ x y` for all `x, y`. -/
@[expose] def RelRefines {X : Type*} (r₁ r₂ : X → X → Prop) : Prop :=
  ∀ x y, r₁ x y → r₂ x y

/-- Definitional unfolding of `RelRefines`. -/
theorem relRefines_def {X : Type*} (r₁ r₂ : X → X → Prop) :
    RelRefines r₁ r₂ = ∀ x y, r₁ x y → r₂ x y := rfl

@[simp, grind =]
theorem relRefines_iff {X : Type*} {r₁ r₂ : X → X → Prop} :
    RelRefines r₁ r₂ ↔ ∀ x y, r₁ x y → r₂ x y := Iff.rfl

/-- An equivalence relation `r` on `List A` is a right congruence when
`r x y → r (x ++ u) (y ++ u)` for all words `x, y, u : List A`. -/
@[expose] def IsRightCongruence (r : List A → List A → Prop) : Prop :=
  Equivalence r ∧ ∀ x y u : List A, r x y → r (x ++ u) (y ++ u)

/-- Definitional unfolding of `IsRightCongruence`. -/
theorem isRightCongruence_def (r : List A → List A → Prop) :
    IsRightCongruence r =
      (Equivalence r ∧ ∀ x y u : List A, r x y → r (x ++ u) (y ++ u)) := rfl

/-- An equivalence relation `r` on `X` has finite rank when `Quot r` is finite. -/
@[expose] def HasFiniteRank {X : Type*} (r : X → X → Prop) : Prop :=
  Finite (Quot r)

/-- Definitional unfolding of `HasFiniteRank`. -/
theorem hasFiniteRank_def {X : Type*} (r : X → X → Prop) :
    HasFiniteRank r = Finite (Quot r) := rfl

end EquivalenceRelations

/-! ### 2. Discrete Decision Processes (§3.1.1) -/

section DDP

/-- A `C`-parametrized Discrete Decision Process `(A, Π, g)` over a finite alphabet `A`. -/
structure DDP (C A : Type*) where
  /-- Finite alphabet instance. -/
  [fintypeA : Fintype A]
  /-- Nonempty feasible set `Π ⊆ List A` modeled as a canonical `Language A`. -/
  feasible : Language A
  /-- Nonemptiness of the feasible set `Π`. -/
  feasible_nonempty : (feasible : Set (List A)).Nonempty
  /-- `C`-parametrized objective function `g(x; c)` (evaluated on feasible strings `x ∈ Π`). -/
  obj : List A → C → ℝ

namespace DDP

variable {C A : Type*} (P : DDP C A)

/-- A DDP is finite when `|Π| < ∞`. -/
@[expose] def IsFinite : Prop :=
  (P.feasible : Set (List A)).Finite

/-- Definitional unfolding of `DDP.IsFinite`. -/
theorem isFinite_def : P.IsFinite = (P.feasible : Set (List A)).Finite := rfl

/-- For a finite DDP, the canonical `Finset (List A)` of all feasible words. -/
@[expose] noncomputable def feasibleFinset (hfin : P.IsFinite) : Finset (List A) :=
  hfin.toFinset

/-- Membership in `P.feasibleFinset hfin` characterizes `x ∈ P.feasible`. -/
@[simp, grind =]
theorem mem_feasibleFinset (hfin : P.IsFinite) (x : List A) :
    x ∈ P.feasibleFinset hfin ↔ x ∈ P.feasible :=
  Set.Finite.mem_toFinset hfin

/-- `P.feasibleFinset hfin` is nonempty. -/
theorem feasibleFinset_nonempty (hfin : P.IsFinite) : (P.feasibleFinset hfin).Nonempty := by
  obtain ⟨x, hx⟩ := P.feasible_nonempty
  exact ⟨x, (P.mem_feasibleFinset hfin x).mpr hx⟩

/-- Depth `d_Π = max_{x ∈ Π} lg(x)` of a finite DDP (Definition `def:dpi`). -/
@[expose] noncomputable def depth (hfin : P.IsFinite) : ℕ :=
  (P.feasibleFinset hfin).sup List.length

/-- Every feasible word has length at most `P.depth hfin`. -/
theorem length_le_depth (hfin : P.IsFinite) {x : List A} (hx : x ∈ P.feasible) :
    x.length ≤ P.depth hfin :=
  Finset.le_sup ((P.mem_feasibleFinset hfin x).mpr hx)

/-- There exists a feasible word attaining length `P.depth hfin`. -/
theorem exists_mem_length_eq_depth (hfin : P.IsFinite) :
    ∃ x ∈ P.feasible, x.length = P.depth hfin := by
  obtain ⟨x, hx, hlen⟩ :=
    Finset.exists_mem_eq_sup (P.feasibleFinset hfin) (P.feasibleFinset_nonempty hfin) List.length
  exact ⟨x, (P.mem_feasibleFinset hfin x).mp hx, hlen.symm⟩

/-- Optimal CO objective value `max_{x ∈ Π} g(x; c)` for a finite DDP. -/
@[expose] noncomputable def optVal (hfin : P.IsFinite) (c : C) : ℝ :=
  (P.feasibleFinset hfin).sup' (P.feasibleFinset_nonempty hfin) fun x ↦ P.obj x c

/-- Every feasible solution satisfies `g(x; c) ≤ optVal`. -/
theorem obj_le_optVal (hfin : P.IsFinite) {x : List A} (hx : x ∈ P.feasible) (c : C) :
    P.obj x c ≤ P.optVal hfin c :=
  Finset.le_sup' (fun y ↦ P.obj y c) ((P.mem_feasibleFinset hfin x).mpr hx)

/-- Attainment of `optVal`: there exists `x ∈ Π` with `g(x; c) = optVal`. -/
theorem exists_optVal_mem (hfin : P.IsFinite) (c : C) :
    ∃ x ∈ P.feasible, P.obj x c = P.optVal hfin c := by
  obtain ⟨x, hx, hmax⟩ :=
    Finset.exists_mem_eq_sup' (P.feasibleFinset_nonempty hfin) fun y ↦ P.obj y c
  exact ⟨x, (P.mem_feasibleFinset hfin x).mp hx, hmax.symm⟩

/-- The DDP equivalence relation `∼_Π` on `List A`, equal to
`Language.NerodeCongruence P.feasible` (Definition `def:simPi`). -/
@[expose] def simPi (x y : List A) : Prop :=
  P.feasible.NerodeCongruence x y

/-- Pointwise characterization `x ∼_Π y ↔ ∀ w, x ++ w ∈ Π ↔ y ++ w ∈ Π`. -/
theorem simPi_iff_forall {x y : List A} :
    P.simPi x y ↔ ∀ w : List A, x ++ w ∈ P.feasible ↔ y ++ w ∈ P.feasible :=
  P.feasible.nerodeCongruence_iff_forall

/-- `simPi` is a right congruence on `List A`. -/
theorem isRightCongruence_simPi : IsRightCongruence P.simPi :=
  ⟨P.feasible.nerodeCongruence_equivalence, fun _ _ u h ↦ h.append_right u⟩

/-- Distinguished initial equivalence class `s_e = {[]}` (`eq:state_e`). -/
@[expose] def stateE : Set (List A) :=
  {[]}

/-- Distinguished dead-end equivalence class `s_∞ = {x | ¬ ∃ w, x ++ w ∈ Π}`
(`eq:state_infinity`). -/
@[expose] def stateInfty : Set (List A) :=
  {x : List A | ¬ ∃ w : List A, x ++ w ∈ P.feasible}

/-- Membership characterization of `stateInfty`. -/
@[simp, grind =]
theorem mem_stateInfty_iff (x : List A) :
    x ∈ P.stateInfty ↔ ¬ ∃ w : List A, x ++ w ∈ P.feasible := Iff.rfl

/-- `[] ∉ P.stateInfty` since `Π` is nonempty. -/
theorem nil_not_mem_stateInfty : ([] : List A) ∉ P.stateInfty := by
  simp only [mem_stateInfty_iff, List.nil_append, not_not]
  exact P.feasible_nonempty

/-- Every feasible word is outside `stateInfty`. -/
theorem not_mem_stateInfty_of_mem {x : List A} (hx : x ∈ P.feasible) : x ∉ P.stateInfty := by
  simp only [mem_stateInfty_iff, not_not]
  exact ⟨[], by simpa using hx⟩

/-- `stateInfty` is closed under right concatenation. -/
theorem append_mem_stateInfty {x : List A} (hx : x ∈ P.stateInfty) (u : List A) :
    x ++ u ∈ P.stateInfty := by
  intro ⟨w, hw⟩
  exact hx ⟨u ++ w, by simpa [List.append_assoc] using hw⟩

/-- `simPi` preserves membership in `stateInfty`. -/
theorem simPi_mem_stateInfty_iff {x y : List A} (hxy : P.simPi x y) :
    x ∈ P.stateInfty ↔ y ∈ P.stateInfty := by
  simp only [mem_stateInfty_iff]
  exact not_congr (exists_congr fun w ↦ P.simPi_iff_forall.mp hxy w)

/-- For a finite DDP, all strings of length `> d_Π` belong to `s_∞`. -/
theorem mem_stateInfty_of_depth_lt (hfin : P.IsFinite) {x : List A}
    (hlen : P.depth hfin < x.length) : x ∈ P.stateInfty := by
  intro ⟨w, hw⟩
  have hle := P.length_le_depth hfin hw
  rw [List.length_append] at hle
  omega

/-- If `x ∈ stateInfty` and `A` is nonempty, `stateInfty` is nonempty; in fact for finite DDPs
any word of length `d_Π + 1` lies in `stateInfty`. -/
theorem stateInfty_nonempty_of_isFinite [Nonempty A] (hfin : P.IsFinite) :
    P.stateInfty.Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty A›
  refine ⟨List.replicate (P.depth hfin + 1) a, P.mem_stateInfty_of_depth_lt hfin ?_⟩
  simp

private lemma fin_fun_heq {α : Type*} {n m : ℕ} (h : n = m) {f : Fin n → α} {g : Fin m → α}
    (hfg : ∀ i : Fin n, f i = g (i.cast h)) : HEq f g := by
  subst h
  exact heq_of_eq (funext fun i ↦ hfg i)

private def listOfBoundedLenEquiv (d : ℕ) :
    {w : List A // w.length ≤ d} ≃ (Σ k : Fin (d + 1), Fin k → A) where
  toFun w := ⟨⟨w.1.length, Nat.lt_succ_of_le w.2⟩, fun i ↦ w.1[i]⟩
  invFun p := ⟨List.ofFn p.2, by simpa using Nat.le_of_lt_succ p.1.2⟩
  left_inv w := by
    ext
    simp [List.ofFn_getElem]
  right_inv p := by
    rcases p with ⟨⟨k, hk⟩, f⟩
    refine Sigma.ext (Fin.ext (by simp)) ?_
    refine fin_fun_heq List.length_ofFn fun i ↦ ?_
    simp; rfl

/-- For a finite DDP, `simPi` has finite rank (`L208`). -/
theorem hasFiniteRank_simPi (hfin : P.IsFinite) : HasFiniteRank P.simPi := by
  rw [hasFiniteRank_def]
  have : Fintype A := P.fintypeA
  have : Fintype (Σ k : Fin (P.depth hfin + 1), Fin k → A) := inferInstance
  let instFin : Finite {w : List A // w.length ≤ P.depth hfin} :=
    Finite.of_equiv _ (listOfBoundedLenEquiv (P.depth hfin)).symm
  let encode : Quot P.simPi → Set {w : List A // w.length ≤ P.depth hfin} :=
    Quot.lift (fun x ↦ {w | x ++ w.1 ∈ P.feasible}) fun x y hxy ↦ by
      ext w
      exact P.simPi_iff_forall.mp hxy w.1
  have hinj : Function.Injective encode := by
    refine Quot.ind fun x ↦ Quot.ind fun y hxy ↦ Quot.sound ?_
    rw [P.simPi_iff_forall]
    intro w
    by_cases hw : w.length ≤ P.depth hfin
    · exact Set.ext_iff.mp hxy ⟨w, hw⟩
    · have hx : x ++ w ∉ P.feasible := fun hm ↦
        hw ((Nat.le_add_left _ _).trans (by
          simpa [List.length_append] using P.length_le_depth hfin hm))
      have hy : y ++ w ∉ P.feasible := fun hm ↦
        hw ((Nat.le_add_left _ _).trans (by
          simpa [List.length_append] using P.length_le_depth hfin hm))
      exact iff_of_false hx hy
  have : Finite (Set {w : List A // w.length ≤ P.depth hfin}) := @Set.instFinite _ instFin
  exact @Finite.of_injective _ _ this encode hinj

end DDP

end DDP

/-! ### 3. Sequential Decision Processes and Karp–Held Theory (§3.1.2, App. A.1) -/

section SDP

/-- A `C`-parametrized Sequential Decision Process `(A, S, s_e, F, λ, h)` (§3.1.2). -/
structure SDP (C A S : Type*) where
  /-- Finite alphabet instance. -/
  [fintypeA : Fintype A]
  /-- Finite state space instance. -/
  [fintypeS : Fintype S]
  /-- Distinguished initial state `s_e ∈ S`. -/
  s0 : S
  /-- Subset of final states `F ⊆ S`. -/
  final : Set S
  /-- Transition map `λ : S × A → S`. -/
  step : S → A → S
  /-- Reward transition map `h : ℝ × S × A × C → ℝ`. -/
  rewardStep : ℝ → S → A → C → ℝ

namespace SDP

variable {C A S : Type*} (M : SDP C A S)

/-- Word-extended transition map `λ*(s, x)` along `x : List A`. -/
@[expose] def transStar (s : S) (x : List A) : S :=
  x.foldl M.step s

@[simp, grind =]
theorem transStar_nil (s : S) : M.transStar s [] = s := rfl

@[simp, grind =]
theorem transStar_cons (s : S) (a : A) (x : List A) :
    M.transStar s (a :: x) = M.transStar (M.step s a) x := rfl

@[simp, grind =]
theorem transStar_singleton (s : S) (a : A) : M.transStar s [a] = M.step s a := rfl

/-- Concatenation identity `λ*(s, x ++ y) = λ*(λ*(s, x), y)`. -/
theorem transStar_append (s : S) (x y : List A) :
    M.transStar s (x ++ y) = M.transStar (M.transStar s x) y :=
  List.foldl_append

/-- Word-extended reward map `h(ξ, s, x; c)` along `x : List A`, matching `eq:h_e` and
`eq:h_recursive` (L1462–1463). -/
@[expose] def rewardStar (ξ : ℝ) (s : S) : List A → C → ℝ
  | [], _ => ξ
  | a :: x, c => rewardStar (M.rewardStep ξ s a c) (M.step s a) x c

@[simp, grind =]
theorem rewardStar_nil (ξ : ℝ) (s : S) (c : C) : M.rewardStar ξ s [] c = ξ := rfl

@[simp, grind =]
theorem rewardStar_cons (ξ : ℝ) (s : S) (a : A) (x : List A) (c : C) :
    M.rewardStar ξ s (a :: x) c = M.rewardStar (M.rewardStep ξ s a c) (M.step s a) x c := rfl

@[simp, grind =]
theorem rewardStar_singleton (ξ : ℝ) (s : S) (a : A) (c : C) :
    M.rewardStar ξ s [a] c = M.rewardStep ξ s a c := rfl

/-- Right-append recursion `h(ξ, s, xa; c) = h(h(ξ, s, x; c), λ*(s, x), a; c)`
(`eq:h_recursive`, L1463). -/
theorem rewardStar_append_singleton (ξ : ℝ) (s : S) (x : List A) (a : A) (c : C) :
    M.rewardStar ξ s (x ++ [a]) c = M.rewardStep (M.rewardStar ξ s x c) (M.transStar s x) a c := by
  induction x generalizing ξ s with
  | nil => simp
  | cons b x ih => simp [ih]

/-- An SDP is additive via incremental reward `ι : S → A → C → ℝ` when
`h(ξ, s, a; c) = ξ + ι(s, a; c)` for all `ξ, s, a, c`. -/
@[expose] def IsAdditive (ι : S → A → C → ℝ) : Prop :=
  ∀ ξ s a c, M.rewardStep ξ s a c = ξ + ι s a c

/-- Additive shift invariance: `h(ξ, s, x; c) = ξ + h(0, s, x; c)`. -/
theorem rewardStar_eq_add_zero {ι : S → A → C → ℝ} (hadd : M.IsAdditive ι)
    (ξ : ℝ) (s : S) (x : List A) (c : C) :
    M.rewardStar ξ s x c = ξ + M.rewardStar 0 s x c := by
  induction x generalizing ξ s with
  | nil => simp
  | cons a x ih =>
    rw [rewardStar_cons, rewardStar_cons, hadd ξ, hadd 0, zero_add,
      ih (ξ + ι s a c) (M.step s a), ih (ι s a c) (M.step s a)]
    ring

/-- **Lemma `lem:recursive_additivity` (Appendix A.1, L1492–1493)**:
for an additive SDP, `h(ξ, s, a :: x; c) = ξ + r(s, a; c) + h(0, λ(s, a), x; c)`. -/
theorem lem_recursive_additivity {ι : S → A → C → ℝ} (hadd : M.IsAdditive ι)
    (ξ : ℝ) (s : S) (a : A) (x : List A) (c : C) :
    M.rewardStar ξ s (a :: x) c = ξ + ι s a c + M.rewardStar 0 (M.step s a) x c := by
  rw [rewardStar_cons, hadd ξ, M.rewardStar_eq_add_zero hadd (ξ + ι s a c) (M.step s a) x c]

/-- Word concatenation additivity `h(ξ, s, x ++ y; c) = h(ξ, s, x; c) + h(0, λ*(s, x), y; c)`. -/
theorem rewardStar_append {ι : S → A → C → ℝ} (hadd : M.IsAdditive ι)
    (ξ : ℝ) (s : S) (x y : List A) (c : C) :
    M.rewardStar ξ s (x ++ y) c = M.rewardStar ξ s x c + M.rewardStar 0 (M.transStar s x) y c := by
  induction x generalizing ξ s with
  | nil =>
    rw [List.nil_append, rewardStar_nil, transStar_nil]
    exact M.rewardStar_eq_add_zero hadd ξ s y c
  | cons a x ih =>
    simp only [List.cons_append, rewardStar_cons, transStar_cons]
    exact ih (M.rewardStep ξ s a c) (M.step s a)

/-- State-equivalence relation `simLambda` on `List A` defined by `λ*(s_e, x) = λ*(s_e, y)`
(Definition `def:sim_lambda`). -/
@[expose] def simLambda (x y : List A) : Prop :=
  M.transStar M.s0 x = M.transStar M.s0 y

/-- `simLambda` is a finite-rank right congruence on `List A`. -/
theorem isRightCongruence_simLambda : IsRightCongruence M.simLambda :=
  ⟨⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩, fun x y u h ↦ by
    change M.transStar M.s0 (x ++ u) = M.transStar M.s0 (y ++ u)
    have hx : M.transStar M.s0 x = M.transStar M.s0 y := h
    rw [transStar_append, transStar_append, hx]⟩

/-- `simLambda` has finite rank because `S` is finite. -/
theorem hasFiniteRank_simLambda : HasFiniteRank M.simLambda := by
  rw [hasFiniteRank_def]
  have : Fintype S := M.fintypeS
  let φ : Quot M.simLambda → S := Quot.lift (M.transStar M.s0) fun _ _ h ↦ h
  have hinj : Function.Injective φ := Quot.ind fun x ↦ Quot.ind fun y h ↦ Quot.sound h
  exact Finite.of_injective φ hinj

/-- An SDP represents a DDP `(A, Π, g)` when:
(i) `Π = {x | λ*(s_e, x) ∈ F}`, and
(ii) `g(x; c) = h(0, s_e, x; c)` for all `x ∈ Π` and `c ∈ C` (Definition `def:represents`). -/
@[expose] def Represents (P : DDP C A) : Prop :=
  (∀ x : List A, x ∈ P.feasible ↔ M.transStar M.s0 x ∈ M.final) ∧
    (∀ x ∈ P.feasible, ∀ c : C, P.obj x c = M.rewardStar 0 M.s0 x c)

end SDP

end SDP

/-! ### 4. Karp–Held Conditions and Canonical Quotient Construction (`thm:KH`) -/

section KarpHeld

variable {C A : Type*}

/-- Conditions (i) and (ii) of Theorem `thm:KH` (L250–258) for a DDP `P` and equivalence relation
`r` on `List A`. -/
@[expose] def IsKHCompatible (P : DDP C A) (r : List A → List A → Prop) : Prop :=
  (IsRightCongruence r ∧ HasFiniteRank r ∧ RelRefines r P.simPi) ∧
    ∀ x y u v : List A, r x y → x ++ u ∈ P.feasible → x ++ v ∈ P.feasible → ∀ c : C,
      P.obj (x ++ u) c - P.obj (y ++ u) c = P.obj (x ++ v) c - P.obj (y ++ v) c

/-- Necessity direction of Karp–Held Theorem `thm:KH` (L248–258): if an additive SDP `M`
represents `P`, then `M.simLambda` satisfies `IsKHCompatible P M.simLambda` and
`[] ∈ Π → ∀ c, g [] c = 0` (under the `k ≡ 0` convention of Footnote 1, L231). -/
theorem kh_conditions_of_represents {P : DDP C A} {S : Type*} (M : SDP C A S)
    {ι : S → A → C → ℝ} (hadd : M.IsAdditive ι) (hrep : M.Represents P) :
    IsKHCompatible P M.simLambda ∧ (([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0) := by
  refine ⟨⟨⟨M.isRightCongruence_simLambda, M.hasFiniteRank_simLambda, ?_⟩, ?_⟩, ?_⟩
  · intro x y hxy
    rw [DDP.simPi_iff_forall]
    intro w
    rw [hrep.1 (x ++ w), hrep.1 (y ++ w), M.transStar_append, M.transStar_append, hxy]
  · intro x y u v hxy hxu hxv c
    have hyu : y ++ u ∈ P.feasible := by
      rw [hrep.1, M.transStar_append, ← hxy, ← M.transStar_append]
      exact (hrep.1 _).mp hxu
    have hyv : y ++ v ∈ P.feasible := by
      rw [hrep.1, M.transStar_append, ← hxy, ← M.transStar_append]
      exact (hrep.1 _).mp hxv
    rw [hrep.2 _ hxu c, hrep.2 _ hyu c, hrep.2 _ hxv c, hrep.2 _ hyv c,
      M.rewardStar_append hadd, M.rewardStar_append hadd,
      M.rewardStar_append hadd, M.rewardStar_append hadd]
    have hst : M.transStar M.s0 x = M.transStar M.s0 y := hxy
    rw [hst]
    ring
  · intro hnil c
    rw [hrep.2 [] hnil c, M.rewardStar_nil]

private lemma rel_of_quot_mk_eq {X : Type*} {r : X → X → Prop} (hr : Equivalence r)
    {x y : X} (h : Quot.mk r x = Quot.mk r y) : r x y :=
  @Quotient.exact X ⟨r, hr⟩ x y h

private noncomputable def khBaseRep {A : Type*} (r : List A → List A → Prop) (s : Quot r) :
    List A := by
  classical
  exact if s = Quot.mk r [] then [] else Quot.out s

private lemma khBaseRep_mk {A : Type*} {r : List A → List A → Prop} (s : Quot r) :
    Quot.mk r (khBaseRep r s) = s := by
  classical
  unfold khBaseRep
  split_ifs with h
  · exact h.symm
  · exact Quot.out_eq s

private lemma khBaseRep_nil {A : Type*} (r : List A → List A → Prop) :
    khBaseRep r (Quot.mk r []) = [] := by
  classical
  simp [khBaseRep]

private lemma kh_prefix_exists (P : DDP C A) (x : List A) :
    ∃ i ∈ Finset.range (x.length + 1), x.take i ∉ P.stateInfty :=
  ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _), by simpa using P.nil_not_mem_stateInfty⟩

private noncomputable def khLongestValidLen (P : DDP C A) (x : List A) : ℕ := by
  classical
  exact (Finset.filter (fun i ↦ x.take i ∉ P.stateInfty)
    (Finset.range (x.length + 1))).sup (fun i : ℕ ↦ i)

private noncomputable def khCore (P : DDP C A) (r : List A → List A → Prop)
    (hKH : IsKHCompatible P r) (z : List A) (c : C) : ℝ := by
  classical
  exact if z ∈ P.feasible then P.obj z c
    else if hz : z ∈ P.stateInfty then 0
    else
      have hex : ∃ u : List A, khBaseRep r (Quot.mk r z) ++ u ∈ P.feasible := by
        have hnz : z ∉ P.stateInfty := hz
        simp only [DDP.mem_stateInfty_iff, not_not] at hnz
        obtain ⟨u, hu⟩ := hnz
        have hrel : r (khBaseRep r (Quot.mk r z)) z :=
          rel_of_quot_mk_eq hKH.1.1.1 (khBaseRep_mk (Quot.mk r z))
        exact ⟨u, (P.simPi_iff_forall.mp (hKH.1.2.2 _ _ hrel) u).mpr hu⟩
      let u0 := Classical.choose hex
      P.obj (z ++ u0) c - P.obj (khBaseRep r (Quot.mk r z) ++ u0) c

/-- Canonical Karp–Held finite-extension value `gTilde(x; c)` (`eq:g_tilde_equals_g`–`eq:g_def`,
L266–282), matching `g` on `Π`, normalized by `gTilde [] c = 0`, agreeing modulo additive state
constants on `List A \ s_∞`, and constant along prefixes entering `s_∞`. -/
noncomputable def khExtension (P : DDP C A) (r : List A → List A → Prop)
    (hKH : IsKHCompatible P r) (x : List A) (c : C) : ℝ := by
  classical
  exact if x ∈ P.stateInfty then
    khCore P r hKH (x.take (khLongestValidLen P x)) c
  else khCore P r hKH x c

private lemma khLongestValidLen_mem (P : DDP C A) (x : List A) :
    khLongestValidLen P x ≤ x.length ∧ x.take (khLongestValidLen P x) ∉ P.stateInfty := by
  classical
  let s : Finset ℕ :=
    Finset.filter (fun i ↦ x.take i ∉ P.stateInfty) (Finset.range (x.length + 1))
  have hs_ne : s.Nonempty := by
    obtain ⟨i, hi1, hi2⟩ := kh_prefix_exists P x
    exact ⟨i, Finset.mem_filter.mpr ⟨hi1, hi2⟩⟩
  obtain ⟨k, hk, hmax⟩ := Finset.exists_mem_eq_sup s hs_ne (fun i : ℕ ↦ i)
  have hkeq : khLongestValidLen P x = k := by
    simpa [khLongestValidLen, s] using hmax
  have hk_filt := Finset.mem_filter.mp hk
  rw [hkeq]
  exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_filt.1), hk_filt.2⟩

private lemma khLongestValidLen_eq_of_not_mem (P : DDP C A) {x : List A}
    (hx : x ∉ P.stateInfty) : khLongestValidLen P x = x.length := by
  classical
  let s : Finset ℕ :=
    Finset.filter (fun i ↦ x.take i ∉ P.stateInfty) (Finset.range (x.length + 1))
  apply le_antisymm
  · exact (khLongestValidLen_mem P x).1
  · have hmem : x.length ∈ s := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_self _), by simpa using hx⟩
    exact Finset.le_sup (f := fun i : ℕ ↦ i) hmem

private lemma khLongestValidLen_append_singleton (P : DDP C A) {x : List A}
    (hx : x ∈ P.stateInfty) (a : A) :
    khLongestValidLen P (x ++ [a]) = khLongestValidLen P x := by
  classical
  have hle_x := (khLongestValidLen_mem P x).1
  have hle_xa := (khLongestValidLen_mem P (x ++ [a])).1
  have htake_xa_not := (khLongestValidLen_mem P (x ++ [a])).2
  have hlt : khLongestValidLen P (x ++ [a]) ≤ x.length := by
    by_contra hgt
    push Not at hgt
    have hlen : khLongestValidLen P (x ++ [a]) = x.length + 1 := by
      rw [List.length_append, List.length_singleton] at hle_xa; omega
    have hfull : (x ++ [a]).take (khLongestValidLen P (x ++ [a])) = x ++ [a] := by
      rw [hlen]
      exact List.take_of_length_le (by rw [List.length_append, List.length_singleton])
    rw [hfull] at htake_xa_not
    exact htake_xa_not (P.append_mem_stateInfty hx [a])
  have h1 : khLongestValidLen P (x ++ [a]) ≤ khLongestValidLen P x := by
    have hmem : khLongestValidLen P (x ++ [a]) ∈
        Finset.filter (fun i ↦ x.take i ∉ P.stateInfty) (Finset.range (x.length + 1)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlt), ?_⟩
      rwa [← List.take_append_of_le_length hlt]
    exact Finset.le_sup (f := fun i : ℕ ↦ i) hmem
  have h2 : khLongestValidLen P x ≤ khLongestValidLen P (x ++ [a]) := by
    have hlt2 : khLongestValidLen P x < (x ++ [a]).length + 1 := by
      rw [List.length_append, List.length_singleton]; omega
    have hmem : khLongestValidLen P x ∈
        Finset.filter (fun i ↦ (x ++ [a]).take i ∉ P.stateInfty)
          (Finset.range ((x ++ [a]).length + 1)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt2, ?_⟩
      rw [List.take_append_of_le_length hle_x]
      exact (khLongestValidLen_mem P x).2
    exact Finset.le_sup (f := fun i : ℕ ↦ i) hmem
  exact le_antisymm h1 h2

private lemma khLongestValidLen_append_singleton_of_not_mem (P : DDP C A) {x : List A}
    (hx : x ∉ P.stateInfty) {a : A} (hxa : x ++ [a] ∈ P.stateInfty) :
    (x ++ [a]).take (khLongestValidLen P (x ++ [a])) = x := by
  have hle_xa := (khLongestValidLen_mem P (x ++ [a])).1
  have hnot := (khLongestValidLen_mem P (x ++ [a])).2
  have hlt : khLongestValidLen P (x ++ [a]) ≤ x.length := by
    by_contra hgt
    push Not at hgt
    have heq : khLongestValidLen P (x ++ [a]) = x.length + 1 := by
      rw [List.length_append, List.length_singleton] at hle_xa; omega
    have hfull : (x ++ [a]).take (khLongestValidLen P (x ++ [a])) = x ++ [a] := by
      rw [heq]
      exact List.take_of_length_le (by rw [List.length_append, List.length_singleton])
    rw [hfull] at hnot
    exact hnot hxa
  have hge : x.length ≤ khLongestValidLen P (x ++ [a]) := by
    classical
    have hlt_len : x.length < (x ++ [a]).length + 1 := by
      rw [List.length_append, List.length_singleton]; omega
    have hmem : x.length ∈
        Finset.filter (fun i ↦ (x ++ [a]).take i ∉ P.stateInfty)
          (Finset.range ((x ++ [a]).length + 1)) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_len, ?_⟩
      simpa using hx
    exact Finset.le_sup (f := fun i : ℕ ↦ i) hmem
  have heq : khLongestValidLen P (x ++ [a]) = x.length := le_antisymm hlt hge
  rw [heq]
  simp

private lemma khExtension_eq_khCore_of_not_mem (P : DDP C A) (r : List A → List A → Prop)
    (hKH : IsKHCompatible P r) {x : List A} (hx : x ∉ P.stateInfty) (c : C) :
    khExtension P r hKH x c = khCore P r hKH x c := by
  classical
  simp only [khExtension, hx, ↓reduceIte]

private lemma khExtension_eq_obj {P : DDP C A} {r : List A → List A → Prop}
    (hKH : IsKHCompatible P r) {x : List A} (hx : x ∈ P.feasible) (c : C) :
    khExtension P r hKH x c = P.obj x c := by
  have hnin : x ∉ P.stateInfty := P.not_mem_stateInfty_of_mem hx
  rw [khExtension_eq_khCore_of_not_mem P r hKH hnin]
  classical
  simp [khCore, hx]

private lemma khExtension_nil {P : DDP C A} {r : List A → List A → Prop}
    (hKH : IsKHCompatible P r) (h_nil : ([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0)
    (c : C) : khExtension P r hKH [] c = 0 := by
  by_cases hmem : ([] : List A) ∈ P.feasible
  · rw [khExtension_eq_obj hKH hmem c, h_nil hmem c]
  · rw [khExtension_eq_khCore_of_not_mem P r hKH P.nil_not_mem_stateInfty]
    classical
    simp only [khCore, hmem, ↓reduceIte, P.nil_not_mem_stateInfty, ↓reduceDIte,
      khBaseRep_nil, sub_self]

private lemma khExtension_append_singleton_of_mem_stateInfty {P : DDP C A}
    {r : List A → List A → Prop} (hKH : IsKHCompatible P r) {x : List A} (a : A)
    (hxa : x ++ [a] ∈ P.stateInfty) (c : C) :
    khExtension P r hKH (x ++ [a]) c = khExtension P r hKH x c := by
  classical
  by_cases hx : x ∈ P.stateInfty
  · have hk : khLongestValidLen P (x ++ [a]) = khLongestValidLen P x :=
      khLongestValidLen_append_singleton P hx a
    have hle : khLongestValidLen P x ≤ x.length := (khLongestValidLen_mem P x).1
    have htake : (x ++ [a]).take (khLongestValidLen P (x ++ [a])) =
        x.take (khLongestValidLen P x) := by
      rw [hk, List.take_append_of_le_length hle]
    simp only [khExtension, hxa, hx, ↓reduceIte, htake]
  · have htake : (x ++ [a]).take (khLongestValidLen P (x ++ [a])) = x :=
      khLongestValidLen_append_singleton_of_not_mem P hx hxa
    simp only [khExtension, hxa, hx, ↓reduceIte, htake]

private lemma khCore_sub_eq_of_not_feasible {P : DDP C A} {r : List A → List A → Prop}
    (hKH : IsKHCompatible P r) {z : List A} (hz_fea : z ∉ P.feasible)
    (hz_inf : z ∉ P.stateInfty) {u0 : List A} (hzu0 : z ++ u0 ∈ P.feasible) (c : C) :
    khCore P r hKH z c = P.obj (z ++ u0) c - P.obj (khBaseRep r (Quot.mk r z) ++ u0) c := by
  classical
  simp only [khCore, hz_fea, ↓reduceIte, hz_inf, ↓reduceDIte]
  set v0 := Classical.choose
    (show ∃ u : List A, khBaseRep r (Quot.mk r z) ++ u ∈ P.feasible from by
      have hrel : r (khBaseRep r (Quot.mk r z)) z :=
        rel_of_quot_mk_eq hKH.1.1.1 (khBaseRep_mk (Quot.mk r z))
      exact ⟨u0, (P.simPi_iff_forall.mp (hKH.1.2.2 _ _ hrel) u0).mpr hzu0⟩)
  have hrel : r (khBaseRep r (Quot.mk r z)) z :=
    rel_of_quot_mk_eq hKH.1.1.1 (khBaseRep_mk (Quot.mk r z))
  have hv0_fea : khBaseRep r (Quot.mk r z) ++ v0 ∈ P.feasible :=
    Classical.choose_spec
      (show ∃ u : List A, khBaseRep r (Quot.mk r z) ++ u ∈ P.feasible from
        ⟨u0, (P.simPi_iff_forall.mp (hKH.1.2.2 _ _ hrel) u0).mpr hzu0⟩)
  have hcond := hKH.2 (khBaseRep r (Quot.mk r z)) z v0 u0 hrel hv0_fea
    ((P.simPi_iff_forall.mp (hKH.1.2.2 _ _ hrel) u0).mpr hzu0) c
  linarith

private lemma khExtension_sub_eq_of_rel {P : DDP C A} {r : List A → List A → Prop}
    (hKH : IsKHCompatible P r) {x y w : List A} (hxy : r x y)
    (hxw : x ++ w ∈ P.feasible) (c : C) :
    khExtension P r hKH y c - khExtension P r hKH x c = P.obj (y ++ w) c - P.obj (x ++ w) c := by
  have hnin_x : x ∉ P.stateInfty := fun hx ↦ hx ⟨w, hxw⟩
  have hyw : y ++ w ∈ P.feasible := (P.simPi_iff_forall.mp (hKH.1.2.2 x y hxy) w).mp hxw
  have hnin_y : y ∉ P.stateInfty := fun hy ↦ hy ⟨w, hyw⟩
  rw [khExtension_eq_khCore_of_not_mem P r hKH hnin_x,
    khExtension_eq_khCore_of_not_mem P r hKH hnin_y]
  by_cases hx_mem : x ∈ P.feasible
  · have hy_mem : y ∈ P.feasible := (hKH.1.2.2 x y hxy).mem_iff.mp hx_mem
    classical
    simp only [khCore, hx_mem, hy_mem, ↓reduceIte]
    have hcond := hKH.2 x y [] w hxy (by simpa using hx_mem) hxw c
    simp only [List.append_nil] at hcond
    linarith
  · have hy_mem : y ∉ P.feasible := fun hy ↦ hx_mem ((hKH.1.2.2 x y hxy).mem_iff.mpr hy)
    rw [khCore_sub_eq_of_not_feasible hKH hx_mem hnin_x hxw c,
      khCore_sub_eq_of_not_feasible hKH hy_mem hnin_y hyw c]
    have hq : Quot.mk r y = Quot.mk r x := (Quot.sound hxy).symm
    rw [hq]
    ring

/-- Canonical Karp–Held incremental reward `ι([x], a; c) = g̃(xa; c) - g̃(x; c)`
(`eq:iota_def`, L285–286). -/
@[expose] noncomputable def khIncrReward (P : DDP C A) (r : List A → List A → Prop)
    (hKH : IsKHCompatible P r) (s : Quot r) (a : A) (c : C) : ℝ :=
  Quot.liftOn s (fun x ↦ khExtension P r hKH (x ++ [a]) c - khExtension P r hKH x c)
    (fun x y hxy ↦ by
      have hxy_a : r (x ++ [a]) (y ++ [a]) := hKH.1.1.2 x y [a] hxy
      by_cases hxa : x ++ [a] ∈ P.stateInfty
      · have hya : y ++ [a] ∈ P.stateInfty :=
          (P.simPi_mem_stateInfty_iff (hKH.1.2.2 _ _ hxy_a)).mp hxa
        rw [khExtension_append_singleton_of_mem_stateInfty hKH a hxa c,
          khExtension_append_singleton_of_mem_stateInfty hKH a hya c, sub_self, sub_self]
      · have hxa_ex : ∃ u' : List A, (x ++ [a]) ++ u' ∈ P.feasible := by
          simpa [DDP.mem_stateInfty_iff] using hxa
        obtain ⟨u', hu'⟩ := hxa_ex
        have hxu' : x ++ ([a] ++ u') ∈ P.feasible := by
          simpa [List.append_assoc] using hu'
        have h1 := khExtension_sub_eq_of_rel hKH hxy_a hu' c
        have h2 := khExtension_sub_eq_of_rel hKH hxy hxu' c
        simp only [List.append_assoc] at h1
        linarith)

@[simp, grind =]
theorem khIncrReward_mk (P : DDP C A) (r : List A → List A → Prop) (hKH : IsKHCompatible P r)
    (x : List A) (a : A) (c : C) :
    khIncrReward P r hKH (Quot.mk r x) a c =
      khExtension P r hKH (x ++ [a]) c - khExtension P r hKH x c := rfl

/-- Equation `eq:zero_incremental_reward` (L1453–1456): transitioning into `s_∞` yields `0`
incremental reward. -/
theorem khIncrReward_eq_zero_of_mem_stateInfty (P : DDP C A) (r : List A → List A → Prop)
    (hKH : IsKHCompatible P r) {x : List A} (a : A) (hxa : x ++ [a] ∈ P.stateInfty) (c : C) :
    khIncrReward P r hKH (Quot.mk r x) a c = 0 := by
  rw [khIncrReward_mk, khExtension_append_singleton_of_mem_stateInfty hKH a hxa c, sub_self]

/-- Canonical Karp–Held quotient SDP constructed from `P` and `r` (`thm:KH` construction,
L260–288). -/
@[expose] noncomputable def khSDP (P : DDP C A) (r : List A → List A → Prop)
    (hKH : IsKHCompatible P r) :
    SDP C A (Quot r) where
  fintypeA := P.fintypeA
  fintypeS := @Fintype.ofFinite _ hKH.1.2.1
  s0 := Quot.mk r []
  final := {s | ∃ x ∈ P.feasible, Quot.mk r x = s}
  step s a := Quot.liftOn s (fun x ↦ Quot.mk r (x ++ [a])) fun _ _ h ↦
    Quot.sound (hKH.1.1.2 _ _ [a] h)
  rewardStep ξ s a c := ξ + khIncrReward P r hKH s a c

theorem khSDP_isAdditive (P : DDP C A) (r : List A → List A → Prop) (hKH : IsKHCompatible P r) :
    (khSDP P r hKH).IsAdditive (khIncrReward P r hKH) := fun _ _ _ _ ↦ rfl

@[simp, grind =]
theorem khSDP_step_mk (P : DDP C A) (r : List A → List A → Prop) (hKH : IsKHCompatible P r)
    (x : List A) (a : A) :
    (khSDP P r hKH).step (Quot.mk r x) a = Quot.mk r (x ++ [a]) := rfl

@[simp, grind =]
theorem khSDP_transStar (P : DDP C A) (r : List A → List A → Prop) (hKH : IsKHCompatible P r)
    (x y : List A) :
    (khSDP P r hKH).transStar (Quot.mk r x) y = Quot.mk r (x ++ y) := by
  induction y generalizing x with
  | nil => simp [SDP.transStar]
  | cons a y ih =>
    rw [SDP.transStar_cons, khSDP_step_mk, ih (x ++ [a]), List.append_assoc, List.singleton_append]

theorem khSDP_transStar_s0 (P : DDP C A) (r : List A → List A → Prop) (hKH : IsKHCompatible P r)
    (x : List A) :
    (khSDP P r hKH).transStar (khSDP P r hKH).s0 x = Quot.mk r x := by
  change (khSDP P r hKH).transStar (Quot.mk r []) x = Quot.mk r x
  rw [khSDP_transStar, List.nil_append]

theorem khSDP_simLambda (P : DDP C A) (r : List A → List A → Prop) (hKH : IsKHCompatible P r)
    (x y : List A) :
    (khSDP P r hKH).simLambda x y ↔ r x y := by
  rw [SDP.simLambda, khSDP_transStar_s0, khSDP_transStar_s0]
  exact ⟨fun h ↦ rel_of_quot_mk_eq hKH.1.1.1 h, Quot.sound⟩

theorem khSDP_rewardStar_s0 (P : DDP C A) (r : List A → List A → Prop) (hKH : IsKHCompatible P r)
    (h_nil : ([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0) (x : List A) (c : C) :
    (khSDP P r hKH).rewardStar 0 (khSDP P r hKH).s0 x c = khExtension P r hKH x c := by
  induction x using List.reverseRecOn with
  | nil => simp [SDP.rewardStar, khExtension_nil hKH h_nil c]
  | append_singleton x a ih =>
    rw [SDP.rewardStar_append_singleton, ih, khSDP_transStar_s0]
    change khExtension P r hKH x c + khIncrReward P r hKH (Quot.mk r x) a c =
      khExtension P r hKH (x ++ [a]) c
    rw [khIncrReward_mk]
    ring

/-- The canonical Karp–Held quotient SDP represents `P` whenever `[] ∈ Π → ∀ c, g [] c = 0`. -/
theorem khSDP_represents (P : DDP C A) (r : List A → List A → Prop) (hKH : IsKHCompatible P r)
    (h_nil : ([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0) :
    (khSDP P r hKH).Represents P := by
  refine ⟨fun x ↦ ?_, fun x hx c ↦ ?_⟩
  · rw [khSDP_transStar_s0]
    refine ⟨fun hx ↦ ⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, hqy⟩
    have hxy : r y x := rel_of_quot_mk_eq hKH.1.1.1 hqy
    exact (hKH.1.2.2 y x hxy).mem_iff.mp hy
  · rw [khSDP_rewardStar_s0 P r hKH h_nil x c, khExtension_eq_obj hKH hx c]

universe u in
/-- **Karp–Held Representation Theorem (`thm:KH`, Theorem 2.5, L248–258, repaired with
empty-string normalization matching `k ≡ 0` in Footnote 1)**:
An additive `C`-parametrized SDP representing `P` with `∼_λ = r` exists if and only if
`IsKHCompatible P r` and `[] ∈ Π → ∀ c, g [] c = 0`. -/
theorem thm_KH {C : Type*} {A : Type u} (P : DDP C A) (r : List A → List A → Prop) :
    (∃ (S : Type u) (M : SDP C A S) (ι : S → A → C → ℝ),
        M.IsAdditive ι ∧ M.Represents P ∧ (∀ x y, M.simLambda x y ↔ r x y)) ↔
      IsKHCompatible P r ∧ (([] : List A) ∈ P.feasible → ∀ c : C, P.obj [] c = 0) := by
  constructor
  · rintro ⟨S, M, ι, hadd, hrep, hsim⟩
    obtain ⟨hkh, hnil⟩ := kh_conditions_of_represents M hadd hrep
    have hcomp : IsKHCompatible P r := by
      refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩
      · refine ⟨fun x ↦ (hsim x x).mp (M.isRightCongruence_simLambda.1.1 x),
          fun h ↦ (hsim _ _).mp (M.isRightCongruence_simLambda.1.2 ((hsim _ _).mpr h)),
          fun h1 h2 ↦ (hsim _ _).mp (M.isRightCongruence_simLambda.1.3
            ((hsim _ _).mpr h1) ((hsim _ _).mpr h2))⟩
      · exact fun x y u h ↦ (hsim _ _).mp
          (M.isRightCongruence_simLambda.2 x y u ((hsim _ _).mpr h))
      · rw [hasFiniteRank_def]
        let f : Quot M.simLambda → Quot r :=
          Quot.lift (Quot.mk r) fun _ _ h ↦ Quot.sound ((hsim _ _).mp h)
        have hsurj : Function.Surjective f := fun q ↦ Quot.inductionOn q fun x ↦ ⟨Quot.mk _ x, rfl⟩
        exact @Finite.of_surjective _ _ hkh.1.2.1 f hsurj
      · exact fun x y h ↦ hkh.1.2.2 x y ((hsim _ _).mpr h)
      · exact fun x y u v h hxu hxv c ↦ hkh.2 x y u v ((hsim _ _).mpr h) hxu hxv c
    exact ⟨hcomp, hnil⟩
  · rintro ⟨hKH, hnil⟩
    exact ⟨Quot r, khSDP P r hKH, khIncrReward P r hKH, khSDP_isAdditive P r hKH,
      khSDP_represents P r hKH hnil, khSDP_simLambda P r hKH⟩

end KarpHeld

end Papers.arxiv_2512_08601
