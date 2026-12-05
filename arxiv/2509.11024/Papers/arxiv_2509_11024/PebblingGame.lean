module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingwen Li, "Applying Hurlbert's Linear
   Optimization Technique to Establish Bounds on Pebbling Numbers", arXiv:2509.11024v1,
   https://arxiv.org/abs/2509.11024v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.LemkeKleitman
public import PaperLib.Combinatorics.GraphPebbling.PathGraph
public import PaperLib.Combinatorics.GraphPebbling.WeightMethod
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Papers.arxiv_2509_11024.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# The Pebbling Game, Fundamental Theorems, and Standard Families (Sections 1 & 3)

This module formalizes the Section 1 background lemmas, Section 3.1–3.2 pebbling definitions and
fundamental results, and Table 15 formulas under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Section 1 background lemmas**: `lemke_kleitman_zeroSum`, `cycle_pebbling_even`, and
   `cycle_pebbling_odd`.
2. **Section 3.1 pebbling definitions**: `PebblingConfig`, `configSize`, `pebblingMove`,
   `IsRSolvable`, `IsSolvable`, `rootPebblingNumber`, `pebblingNumber`, and
   `pebblingNumber_eq_iSup_rootPebblingNumber`.
3. **Section 3.2 fundamental results**: `path_root_choice` (including the endpoint iff
   characterization), `path_pebbling_number`, `pebbling_number_ge_order`,
   `complete_graph_pebbling_number`, `cycle_five_pebbling_le_five` (proved elementarily via the
   `P_3`-split and `0+5`/`1+4`/`2+3` case analysis without `WeightMethod`),
   `cycle_five_pebbling_eq_five`, and `petersen_pebbling_eq_ten` via the outer-cycle 3-case split
   and `petersen_vertexTransitive`.
4. **Table 15 & erratum**: `hypercube_pebbling_number` (`π(Q_d) = 2 ^ d` via Chung's 2-pebbling
   induction) and `table15_odd_cycle_typo_counterexample` (`2⌊(2·2+1)/3⌋+1 = 3 ≠ 5 = π(C_5)`).
-/

public section

namespace Papers.arxiv_2509_11024

open SimpleGraph

/-! ## Section 1: Zero-Sum and Cycle Background Lemmas -/

section IntroBackground

/-- Lemke–Kleitman zero-sum subsequence theorem in `ZMod n` for `n ≥ 1`. -/
theorem lemke_kleitman_zeroSum {n : ℕ} [NeZero n] (g : Fin n → ZMod n) :
    ∃ K : Finset (Fin n),
      K.Nonempty ∧ ∑ k ∈ K, g k = 0 ∧ ∑ k ∈ K, (1 : ℚ) / (addOrderOf (g k) : ℚ) ≤ 1 :=
  ZMod.lemkeKleitman g

/-- Pebbling number of an even cycle `C_{2k}` (`k ≥ 1`): `π(C_{2k}) = 2 ^ k`. -/
theorem cycle_pebbling_even {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (2 * k)).pebblingNumber = ((2 ^ k : ℕ) : ℕ∞) :=
  SimpleGraph.pebblingNumber_cycleGraph_even hk

/-- Pebbling number of an odd cycle `C_{2k+1}` (`k ≥ 1`):
`π(C_{2k+1}) = 2 * ⌊2 ^ (k + 1) / 3⌋ + 1`. -/
theorem cycle_pebbling_odd {k : ℕ} (hk : 1 ≤ k) :
    (cycleGraph (2 * k + 1)).pebblingNumber = ((2 * (2 ^ (k + 1) / 3) + 1 : ℕ) : ℕ∞) :=
  SimpleGraph.pebblingNumber_cycleGraph_odd hk

end IntroBackground

/-! ## Section 3.1: The Pebbling Game -/

section PebblingDefinitions

/-- A pebble configuration assigns a natural number of pebbles to each vertex. -/
abbrev PebblingConfig (V : Type*) := V → ℕ

/-- The total number of pebbles `|C|` in a configuration `C`. -/
def configSize {V : Type*} [Fintype V] (C : PebblingConfig V) : ℕ :=
  SimpleGraph.pebblingSize C

/-- Definitional bridge for `configSize`. -/
theorem configSize_def {V : Type*} [Fintype V] :
    (configSize : PebblingConfig V → ℕ) = SimpleGraph.pebblingSize := by rfl

/-- Applied evaluation lemma for `configSize`. -/
@[simp]
theorem configSize_eq {V : Type*} [Fintype V] (C : PebblingConfig V) :
    configSize C = SimpleGraph.pebblingSize C := by rfl

/-- A single pebbling move removing two pebbles from `u` and adding one pebble to `v`. -/
def pebblingMove {V : Type*} [DecidableEq V] (C : PebblingConfig V) (u v : V) :
    PebblingConfig V :=
  SimpleGraph.pebblingMove C u v

/-- Definitional bridge for `pebblingMove`. -/
theorem pebblingMove_def {V : Type*} [DecidableEq V] :
    (pebblingMove : PebblingConfig V → V → V → PebblingConfig V) =
      SimpleGraph.pebblingMove := by rfl

/-- Applied evaluation lemma for `pebblingMove`. -/
@[simp]
theorem pebblingMove_eq {V : Type*} [DecidableEq V] (C : PebblingConfig V) (u v : V) :
    pebblingMove C u v = SimpleGraph.pebblingMove C u v := by rfl

/-- A configuration `C` on `G` is `r`-solvable if a sequence of pebbling moves places at least one
pebble on the root `r`. -/
def IsRSolvable {V : Type*} (G : SimpleGraph V) (C : PebblingConfig V) (r : V) : Prop :=
  G.PebblingReachable C r

/-- Definitional bridge for `IsRSolvable`. -/
theorem isRSolvable_def {V : Type*} (G : SimpleGraph V) (C : PebblingConfig V) (r : V) :
    IsRSolvable G C r = G.PebblingReachable C r := by rfl

/-- Characterization of `IsRSolvable` via `SimpleGraph.PebblingReachable`. -/
@[simp]
theorem isRSolvable_iff {V : Type*} {G : SimpleGraph V} {C : PebblingConfig V} {r : V} :
    IsRSolvable G C r ↔ G.PebblingReachable C r := by exact Iff.rfl

/-- A configuration `C` on `G` is solvable if it is `r`-solvable for every root `r`. -/
def IsSolvable {V : Type*} (G : SimpleGraph V) (C : PebblingConfig V) : Prop :=
  G.IsPebblingSolvable C

/-- Definitional bridge for `IsSolvable`. -/
theorem isSolvable_def {V : Type*} (G : SimpleGraph V) (C : PebblingConfig V) :
    IsSolvable G C = G.IsPebblingSolvable C := by rfl

/-- Characterization of `IsSolvable` via `SimpleGraph.IsPebblingSolvable`. -/
@[simp]
theorem isSolvable_iff {V : Type*} {G : SimpleGraph V} {C : PebblingConfig V} :
    IsSolvable G C ↔ G.IsPebblingSolvable C := by exact Iff.rfl

/-- The rooted pebbling number `π(G, r)` of `G` at root `r`. -/
noncomputable def rootPebblingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) : ℕ∞ :=
  G.rootPebblingNumber r

/-- Definitional bridge for `rootPebblingNumber`. -/
theorem rootPebblingNumber_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    rootPebblingNumber G = G.rootPebblingNumber := by rfl

/-- Applied evaluation lemma for `rootPebblingNumber`. -/
@[simp]
theorem rootPebblingNumber_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (r : V) :
    rootPebblingNumber G r = G.rootPebblingNumber r := by rfl

/-- The pebbling number `π(G)` of a finite graph `G`. -/
noncomputable def pebblingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ∞ :=
  G.pebblingNumber

/-- Definitional bridge for `pebblingNumber`. -/
theorem pebblingNumber_def {V : Type*} [Fintype V] :
    (pebblingNumber : SimpleGraph V → ℕ∞) = fun G ↦ G.pebblingNumber := by rfl

/-- Applied evaluation lemma for `pebblingNumber`. -/
@[simp]
theorem pebblingNumber_eq {V : Type*} [Fintype V] (G : SimpleGraph V) :
    pebblingNumber G = G.pebblingNumber := by rfl

/-- The pebbling number `π(G)` equals the supremum of rooted pebbling numbers `π(G, r)`. -/
theorem pebblingNumber_eq_iSup_rootPebblingNumber {V : Type*} [Fintype V] (G : SimpleGraph V) :
    pebblingNumber G = ⨆ r : V, rootPebblingNumber G r := by
  simp [SimpleGraph.pebblingNumber_eq_iSup_rootPebblingNumber]

end PebblingDefinitions

section InjectiveHomPebbling

private lemma pebblingSteps_lift_of_injHom {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H) (hf : Function.Injective f)
    {C' : V → ℕ} (D : W → ℕ) (hreach : G.PebblingSteps (D ∘ f) C') :
    ∃ D' : W → ℕ, H.PebblingSteps D D' ∧ (∀ v : V, D' (f v) = C' v) ∧
      (∀ w : W, (¬ ∃ v : V, f v = w) → D' w = D w) := by
  classical
  have hstep : ∀ {C₁ C₂ : V → ℕ}, G.PebblingStep C₁ C₂ →
      H.PebblingSteps (Function.extend f C₁ D) (Function.extend f C₂ D) := by
    intro C₁ C₂ h
    obtain ⟨u, v, hadj, hu, rfl⟩ := SimpleGraph.pebblingStep_iff_exists_pebblingMove.mp h
    refine PebblingSteps.single ?_
    have htr : Function.extend f (SimpleGraph.pebblingMove C₁ u v) D =
        SimpleGraph.pebblingMove (Function.extend f C₁ D) (f u) (f v) := by
      funext w
      by_cases hwv : w = f v
      · subst hwv; rw [hf.extend_apply, SimpleGraph.pebblingMove_apply_target,
          SimpleGraph.pebblingMove_apply_target, hf.extend_apply]
      · by_cases hwu : w = f u
        · subst hwu; rw [hf.extend_apply, SimpleGraph.pebblingMove_apply_source C₁
            (fun h ↦ hwv (congrArg f h)), SimpleGraph.pebblingMove_apply_source _ hwv,
            hf.extend_apply]
        · rw [SimpleGraph.pebblingMove_apply_of_ne _ hwu hwv]
          by_cases hw : ∃ x : V, f x = w
          · obtain ⟨x, rfl⟩ := hw
            rw [hf.extend_apply, SimpleGraph.pebblingMove_apply_of_ne C₁
              (fun h ↦ hwu (congrArg f h)) (fun h ↦ hwv (congrArg f h)), hf.extend_apply]
          · rw [Function.extend_apply' _ _ _ hw, Function.extend_apply' _ _ _ hw]
    rw [htr]
    exact SimpleGraph.pebblingStep_pebblingMove (f.map_rel hadj) (by rw [hf.extend_apply]; exact hu)
  have hreach' : H.PebblingSteps (Function.extend f (D ∘ f) D) (Function.extend f C' D) := by
    induction hreach using PebblingSteps.tail_induction_on with
    | refl => exact PebblingSteps.refl _
    | tail _ hs ih => exact ih.trans (hstep hs)
  have heq : Function.extend f (D ∘ f) D = D := funext fun w ↦ by
    by_cases hw : ∃ v : V, f v = w
    · obtain ⟨v, rfl⟩ := hw; exact hf.extend_apply (D ∘ f) D v
    · exact Function.extend_apply' _ _ _ hw
  rw [heq] at hreach'
  exact ⟨Function.extend f C' D, hreach', fun v ↦ hf.extend_apply C' D v,
    fun w hw ↦ Function.extend_apply' C' D w hw⟩

end InjectiveHomPebbling

/-! ## Section 3.2: Fundamental Theorems and Standard Families -/

section FundamentalTheorems

/-- On a path `P_n` (`1 ≤ n`), the rooted pebbling number at any vertex is bounded above by the
endpoint values, both endpoints share the same rooted pebbling number, and the maximum is achieved
if and only if the root is an endpoint `0` or `n - 1`. -/
theorem path_root_choice {n : ℕ} (hn : 1 ≤ n) (r : Fin n) :
    (pathGraph n).rootPebblingNumber r ≤ (pathGraph n).rootPebblingNumber ⟨0, hn⟩ ∧
      (pathGraph n).rootPebblingNumber ⟨0, hn⟩ =
        (pathGraph n).rootPebblingNumber ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ ∧
      ((pathGraph n).rootPebblingNumber r = (pathGraph n).rootPebblingNumber ⟨0, hn⟩ ↔
        r.1 = 0 ∨ r.1 = n - 1) := by
  have h0 : (pathGraph n).rootPebblingNumber ⟨0, hn⟩ = ((2 ^ (n - 1) : ℕ) : ℕ∞) := by
    rw [SimpleGraph.rootPebblingNumber_pathGraph hn ⟨0, hn⟩]
    have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    simp only [pow_zero, Nat.sub_zero]; exact congrArg Nat.cast (by omega)
  have hn1 : (pathGraph n).rootPebblingNumber ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ =
      ((2 ^ (n - 1) : ℕ) : ℕ∞) := by
    rw [SimpleGraph.rootPebblingNumber_pathGraph hn ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩]
    have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
    simp only [Nat.sub_self, pow_zero]; exact congrArg Nat.cast (by omega)
  have h0n : (pathGraph n).rootPebblingNumber ⟨0, hn⟩ =
      (pathGraph n).rootPebblingNumber ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ := h0.trans hn1.symm
  refine ⟨(SimpleGraph.rootPebblingNumber_pathGraph_le_endpoints hn r).1, h0n, ?_⟩
  constructor
  · intro heq
    rw [SimpleGraph.rootPebblingNumber_pathGraph hn r, h0] at heq
    have hnat : 2 ^ r.1 + 2 ^ (n - 1 - r.1) - 1 = 2 ^ (n - 1) := Nat.cast_injective heq
    by_contra hnot
    have ha : 1 ≤ r.1 := by omega
    have hb : 1 ≤ n - 1 - r.1 := by omega
    have hx : 2 ≤ 2 ^ r.1 := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) ha
    have hy : 2 ≤ 2 ^ (n - 1 - r.1) := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb
    obtain ⟨a, ha'⟩ := Nat.exists_eq_add_of_le' hx
    obtain ⟨b, hb'⟩ := Nat.exists_eq_add_of_le' hy
    have hmul : 2 ^ r.1 * 2 ^ (n - 1 - r.1) = 2 ^ (n - 1) := by
      rw [← pow_add, show r.1 + (n - 1 - r.1) = n - 1 by omega]
    rw [ha', hb', Nat.add_mul, Nat.mul_add, Nat.mul_add] at hmul
    omega
  · rintro (hr0 | hrn)
    · rw [show r = ⟨0, hn⟩ from Fin.ext hr0]
    · rw [show r = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ from Fin.ext hrn, h0n]

/-- Pebbling number of a path `P_n` (`1 ≤ n`): `π(P_n) = 2 ^ (n - 1)`. -/
theorem path_pebbling_number {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).pebblingNumber = ((2 ^ (n - 1) : ℕ) : ℕ∞) :=
  SimpleGraph.pebblingNumber_pathGraph hn

/-- Lower bound by graph order: `|V(G)| ≤ π(G)` for every finite graph `G`. -/
theorem pebbling_number_ge_order {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (graphOrder G : ℕ∞) ≤ G.pebblingNumber := by
  rw [graphOrder_eq]
  exact SimpleGraph.card_le_pebblingNumber G

/-- Pebbling number of the complete graph `K_n`: `π(K_n) = n`. -/
theorem complete_graph_pebbling_number (n : ℕ) :
    (completeGraph (Fin n)).pebblingNumber = n := by
  rw [SimpleGraph.completeGraph_eq_top, SimpleGraph.pebblingNumber_top, Fintype.card_fin]

private def cycle5RotIso (r : Fin 5) : cycleGraph 5 ≃g cycleGraph 5 where
  toFun x := x + r
  invFun x := x - r
  left_inv x := add_sub_cancel_right x r
  right_inv x := sub_add_cancel x r
  map_rel_iff' := by
    simp only [SimpleGraph.cycleGraph_adj', Equiv.coe_fn_mk, add_sub_add_right_eq_sub, implies_true]

private def cycle5NegIso : cycleGraph 5 ≃g cycleGraph 5 where
  toFun x := -x
  invFun x := -x
  left_inv := neg_neg
  right_inv := neg_neg
  map_rel_iff' := by
    intro a b
    simp only [SimpleGraph.cycleGraph_adj', Equiv.coe_fn_mk, neg_sub_neg]
    exact or_comm

private def p3Left : pathGraph 3 →g cycleGraph 5 where
  toFun i := ⟨i.1, by omega⟩
  map_rel' {i j} hij := by
    fin_cases i <;> fin_cases j <;> simp [pathGraph_adj, cycleGraph_adj'] at hij ⊢

private def p3Right : pathGraph 3 →g cycleGraph 5 :=
  cycle5NegIso.toHom.comp p3Left

private lemma p3Left_inj : Function.Injective p3Left := fun _ _ h ↦
  Fin.ext (by simpa [p3Left] using congrArg Fin.val h)

private lemma p3Right_inj : Function.Injective p3Right :=
  cycle5NegIso.injective.comp p3Left_inj

private lemma cycle5_of_p3 {C : Fin 5 → ℕ} (f : pathGraph 3 →g cycleGraph 5)
    (hf : Function.Injective f) (hf0 : f 0 = 0) (h4 : 4 ≤ SimpleGraph.pebblingSize (C ∘ f)) :
    (cycleGraph 5).PebblingReachable C 0 := by
  have huniv : (pathGraph 3).IsPebblingUniversal 4 := by
    have hp := path_pebbling_number (n := 3) (by decide)
    norm_num at hp
    exact SimpleGraph.pebblingNumber_le_coe_iff.mp (le_of_eq hp)
  have hsol : (pathGraph 3).PebblingReachable (C ∘ f) 0 :=
    (SimpleGraph.isPebblingUniversal_iff_forall_le.mp huniv) (C ∘ f) h4 0
  obtain ⟨C', hreach, hC'⟩ := SimpleGraph.pebblingReachable_iff_exists.mp hsol
  obtain ⟨D', hDreach, hD'f, _⟩ := pebblingSteps_lift_of_injHom f hf C hreach
  exact SimpleGraph.pebblingReachable_iff_exists.mpr ⟨D', hDreach, by rw [← hf0, hD'f]; exact hC'⟩

private lemma cycle5_move_reach {C : Fin 5 → ℕ} {u v : Fin 5}
    (hadj : (cycleGraph 5).Adj u v) (hu : 2 ≤ C u) :
    (cycleGraph 5).PebblingSteps C (SimpleGraph.pebblingMove C u v) :=
  PebblingSteps.single (SimpleGraph.pebblingStep_pebblingMove hadj hu)

private lemma cycle5_two_three {C : Fin 5 → ℕ}
    (h12 : C 1 + C 2 = 3) (h34 : C 3 + C 4 = 2) :
    (cycleGraph 5).PebblingReachable C 0 := by
  have h10 : (cycleGraph 5).Adj 1 0 := by rw [SimpleGraph.cycleGraph_adj']; decide
  have h21 : (cycleGraph 5).Adj 2 1 := by rw [SimpleGraph.cycleGraph_adj']; decide
  have h40 : (cycleGraph 5).Adj 4 0 := by rw [SimpleGraph.cycleGraph_adj']; decide
  have h23 : (cycleGraph 5).Adj 2 3 := by rw [SimpleGraph.cycleGraph_adj']; decide
  have h34_adj : (cycleGraph 5).Adj 3 4 := by rw [SimpleGraph.cycleGraph_adj']; decide
  have h32 : (cycleGraph 5).Adj 3 2 := by rw [SimpleGraph.cycleGraph_adj']; decide
  by_cases hc1_2 : 2 ≤ C 1
  · exact SimpleGraph.pebblingReachable_iff_exists.mpr
      ⟨SimpleGraph.pebblingMove C 1 0, cycle5_move_reach h10 hc1_2, by simp⟩
  · by_cases hc1_1 : C 1 = 1
    · let C₁ := SimpleGraph.pebblingMove C 2 1
      have hC1_1 : 2 ≤ C₁ 1 := by simp [C₁]; omega
      exact SimpleGraph.pebblingReachable_iff_exists.mpr ⟨SimpleGraph.pebblingMove C₁ 1 0,
        (cycle5_move_reach h21 (by omega)).trans (cycle5_move_reach h10 hC1_1), by simp⟩
    · have hc2_3 : C 2 = 3 := by omega
      by_cases hc4_2 : 2 ≤ C 4
      · exact SimpleGraph.pebblingReachable_iff_exists.mpr
          ⟨SimpleGraph.pebblingMove C 4 0, cycle5_move_reach h40 hc4_2, by simp⟩
      · by_cases hc4_1 : C 4 = 1
        · let C₁ := SimpleGraph.pebblingMove C 2 3
          have hC1_3 : 2 ≤ C₁ 3 := by simp [C₁]; omega
          let C₂ := SimpleGraph.pebblingMove C₁ 3 4
          have hC2_4 : 2 ≤ C₂ 4 := by
            have hC1_4 : C₁ 4 = 1 := by
              dsimp only [C₁]
              rw [SimpleGraph.pebblingMove_apply_of_ne C (by decide) (by decide)]; exact hc4_1
            simp [C₂, hC1_4]
          exact SimpleGraph.pebblingReachable_iff_exists.mpr ⟨SimpleGraph.pebblingMove C₂ 4 0,
            (cycle5_move_reach h23 (by omega)).trans
              ((cycle5_move_reach h34_adj hC1_3).trans (cycle5_move_reach h40 hC2_4)), by simp⟩
        · let C₁ := SimpleGraph.pebblingMove C 3 2
          have hC1_2 : 4 ≤ C₁ 2 := by simp [C₁, hc2_3]
          obtain ⟨C₂, h21_mul, _, hC2_1, _⟩ := PebblingSteps.transfer_mul h21 2 hC1_2
          exact SimpleGraph.pebblingReachable_iff_exists.mpr ⟨SimpleGraph.pebblingMove C₂ 1 0,
            (cycle5_move_reach h32 (by omega)).trans
              (h21_mul.trans (cycle5_move_reach h10 (by omega))), by simp⟩

/-- Upper bound on the 5-cycle: `π(C_5) ≤ 5` (via the `P_3`-split and `0+5`/`1+4`/`2+3`
elementary case analysis). -/
theorem cycle_five_pebbling_le_five : (cycleGraph 5).pebblingNumber ≤ 5 := by
  have hroot0 : ∀ C : Fin 5 → ℕ, SimpleGraph.pebblingSize C = 5 →
      (cycleGraph 5).PebblingReachable C 0 := by
    intro C hC
    have hsum : C 0 + C 1 + C 2 + C 3 + C 4 = 5 := by
      simpa [SimpleGraph.pebblingSize_def, Fin.sum_univ_five] using hC
    by_cases h0 : 1 ≤ C 0
    · exact SimpleGraph.canReachTarget_of_le h0
    · by_cases hL4 : 4 ≤ C 1 + C 2
      · exact cycle5_of_p3 p3Left p3Left_inj rfl (by
          simpa [SimpleGraph.pebblingSize_def, Fin.sum_univ_three, p3Left] using by omega)
      · by_cases hR4 : 4 ≤ C 3 + C 4
        · refine cycle5_of_p3 p3Right p3Right_inj rfl ?_
          have hp3r : p3Right 0 = 0 ∧ p3Right 1 = 4 ∧ p3Right 2 = 3 := ⟨rfl, rfl, rfl⟩
          rw [SimpleGraph.pebblingSize_def, Fin.sum_univ_three]
          simp only [Function.comp_apply, hp3r.1, hp3r.2.1, hp3r.2.2]; omega
        · have hcases : (C 1 + C 2 = 3 ∧ C 3 + C 4 = 2) ∨
              (C 4 + C 3 = 3 ∧ C 1 + C 2 = 2) := by omega
          rcases hcases with ⟨h12, h34⟩ | ⟨h43, h12⟩
          · exact cycle5_two_three h12 h34
          · have hn : cycle5NegIso.symm 1 = 4 ∧ cycle5NegIso.symm 2 = 3 ∧
                cycle5NegIso.symm 3 = 2 ∧ cycle5NegIso.symm 4 = 1 := ⟨rfl, rfl, rfl, rfl⟩
            have hsol : (cycleGraph 5).PebblingReachable (C ∘ cycle5NegIso.symm) 0 :=
              cycle5_two_three
                (by simp only [Function.comp_apply, hn.1, hn.2.1]; omega)
                (by simp only [Function.comp_apply, hn.2.2.1, hn.2.2.2]; omega)
            have h0n : cycle5NegIso 0 = 0 := rfl
            rw [← h0n] at hsol
            exact (cycle5NegIso.pebblingReachable_iff).mp hsol
  change (cycleGraph 5).pebblingNumber ≤ ((5 : ℕ) : ℕ∞)
  rw [SimpleGraph.pebblingNumber_le_coe_iff,
    SimpleGraph.isPebblingUniversal_iff_forall_isRootPebblingUniversal]
  intro r
  rw [SimpleGraph.isRootPebblingUniversal_iff_forall]
  intro C hC
  let e := (cycle5RotIso r).symm
  have hcnt : SimpleGraph.pebblingSize (C ∘ e.symm) = 5 := by
    change SimpleGraph.pebblingSize (C ∘ e.symm.toEquiv) = 5
    rw [SimpleGraph.pebblingSize_comp_equiv e.symm.toEquiv, hC]
  have hsol := hroot0 (C ∘ e.symm) hcnt
  have h0r : e r = 0 := sub_self r
  rw [← h0r] at hsol
  exact (e.pebblingReachable_iff).mp hsol

/-- Exact pebbling number of the 5-cycle: `π(C_5) = 5`. -/
theorem cycle_five_pebbling_eq_five : (cycleGraph 5).pebblingNumber = 5 := by
  refine le_antisymm cycle_five_pebbling_le_five ?_
  simpa using pebbling_number_ge_order (cycleGraph 5)

end FundamentalTheorems

section PetersenPebbling

private lemma cycle5_injHom_rootSolvable (f : cycleGraph 5 →g petersen)
    (hf : Function.Injective f) {D : Fin 5 × Bool → ℕ} {i₀ : Fin 5}
    (h5 : 5 ≤ ∑ i : Fin 5, D (f i)) :
    petersen.PebblingReachable D (f i₀) := by
  have huniv : (cycleGraph 5).IsRootPebblingUniversal i₀ 5 := by
    have hle : (cycleGraph 5).rootPebblingNumber i₀ ≤ 5 :=
      ((cycleGraph 5).rootPebblingNumber_le_pebblingNumber i₀).trans cycle_five_pebbling_le_five
    exact SimpleGraph.rootPebblingNumber_le_coe_iff.mp hle
  have hcnt : 5 ≤ SimpleGraph.pebblingSize (D ∘ f) := by
    simpa [SimpleGraph.pebblingSize_def] using h5
  have hsol : (cycleGraph 5).PebblingReachable (D ∘ f) i₀ :=
    (SimpleGraph.isRootPebblingUniversal_iff_forall.mp (huniv.mono_size hcnt)) (D ∘ f) rfl
  obtain ⟨C', hreach, hC'⟩ := SimpleGraph.pebblingReachable_iff_exists.mp hsol
  obtain ⟨D', hDreach, hD'f, _⟩ := pebblingSteps_lift_of_injHom f hf D hreach
  exact SimpleGraph.pebblingReachable_iff_exists.mpr ⟨D', hDreach, by rw [hD'f]; exact hC'⟩

private lemma petersen_pebblingSize_eq (C : Fin 5 × Bool → ℕ) :
    SimpleGraph.pebblingSize C = C (0, false) + C (1, false) + C (2, false) + C (3, false) +
      C (4, false) + C (0, true) + C (1, true) + C (2, true) + C (3, true) + C (4, true) := by
  rw [SimpleGraph.pebblingSize_def, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_five, Fintype.sum_bool]; ring

private def c5Vec (v0 v1 v2 v3 v4 : Fin 5 × Bool) : Fin 5 → Fin 5 × Bool
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4

private def mkC5Hom (v0 v1 v2 v3 v4 : Fin 5 × Bool)
    (h01 : petersen.Adj v0 v1) (h12 : petersen.Adj v1 v2)
    (h23 : petersen.Adj v2 v3) (h34 : petersen.Adj v3 v4)
    (h40 : petersen.Adj v4 v0) : cycleGraph 5 →g petersen where
  toFun := c5Vec v0 v1 v2 v3 v4
  map_rel' {i j} hij := by
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | exact h01 | exact h01.symm | exact h12 | exact h12.symm | exact h23 | exact h23.symm
      | exact h34 | exact h34.symm | exact h40 | exact h40.symm

private lemma mkC5Hom_inj {v0 v1 v2 v3 v4 : Fin 5 × Bool}
    {h01 : petersen.Adj v0 v1} {h12 : petersen.Adj v1 v2}
    {h23 : petersen.Adj v2 v3} {h34 : petersen.Adj v3 v4} {h40 : petersen.Adj v4 v0}
    (hnodup : ([v0, v1, v2, v3, v4] : List (Fin 5 × Bool)).Nodup) :
    Function.Injective (mkC5Hom v0 v1 v2 v3 v4 h01 h12 h23 h34 h40) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all [mkC5Hom, c5Vec]

private lemma mkC5Hom_sum (C : Fin 5 × Bool → ℕ) (v0 v1 v2 v3 v4 : Fin 5 × Bool)
    {h01 : petersen.Adj v0 v1} {h12 : petersen.Adj v1 v2}
    {h23 : petersen.Adj v2 v3} {h34 : petersen.Adj v3 v4} {h40 : petersen.Adj v4 v0} :
    ∑ i : Fin 5, C (mkC5Hom v0 v1 v2 v3 v4 h01 h12 h23 h34 h40 i) =
      C v0 + C v1 + C v2 + C v3 + C v4 := by
  simp only [Fin.sum_univ_five]; rfl

private lemma petersen_case2_neighbor {C : Fin 5 × Bool → ℕ} {s : Fin 5 × Bool}
    (hs_adj : petersen.Adj s (0, false)) (hs1 : C s = 1)
    (fr fs : cycleGraph 5 →g petersen)
    (hfr_inj : Function.Injective fr) (hfs_inj : Function.Injective fs)
    (hfr0 : fr 0 = (0, false)) (hfs0 : fs 0 = s)
    (hpart : 10 ≤ (∑ i : Fin 5, C (fr i)) + (∑ i : Fin 5, C (fs i))) :
    petersen.PebblingReachable C (0, false) := by
  by_cases hr : 5 ≤ ∑ i : Fin 5, C (fr i)
  · simpa [hfr0] using cycle5_injHom_rootSolvable fr hfr_inj (i₀ := 0) hr
  · have hs6 : 6 ≤ ∑ i : Fin 5, C (fs i) := by omega
    let C' : Fin 5 × Bool → ℕ := fun w ↦ if w = s then C s - 1 else C w
    let ind : Fin 5 × Bool → ℕ := fun w ↦ if w = s then 1 else 0
    have hC_eq : C = C' + ind := funext fun w ↦ by
      dsimp only [C', ind]; rw [Pi.add_apply]; split_ifs with hw <;> [subst hw; skip] <;> omega
    have hs5 : 5 ≤ ∑ i : Fin 5, C' (fs i) := by
      have hterm : ∀ i : Fin 5, C (fs i) = C' (fs i) + (if i = 0 then 1 else 0) := fun i ↦ by
        by_cases hi : i = 0
        · subst hi; simp [C', hfs0, hs1]
        · have hne : fs i ≠ s := by rw [← hfs0]; exact hfs_inj.ne hi
          simp [C', hi, hne]
      have hdiff : (∑ i : Fin 5, C (fs i)) = (∑ i : Fin 5, C' (fs i)) + 1 := by
        simp_rw [hterm, Finset.sum_add_distrib]; simp
      omega
    have hsol_s : petersen.PebblingReachable C' s := by
      simpa [hfs0] using cycle5_injHom_rootSolvable fs hfs_inj (i₀ := 0) hs5
    obtain ⟨D, hreachD, hDs⟩ := SimpleGraph.pebblingReachable_iff_exists.mp hsol_s
    let D₁ : Fin 5 × Bool → ℕ := D + ind
    have hreach1 : petersen.PebblingSteps C D₁ := by rw [hC_eq]; exact hreachD.add_right ind
    have hDs2 : 2 ≤ D₁ s := by simp [D₁, ind]; omega
    exact SimpleGraph.pebblingReachable_iff_exists.mpr
      ⟨SimpleGraph.pebblingMove D₁ s (0, false),
        hreach1.trans (PebblingSteps.single (SimpleGraph.pebblingStep_pebblingMove hs_adj hDs2)),
        by simp⟩

private lemma petersen_case3_skew {C : Fin 5 × Bool → ℕ}
    {n m n₀ u₁ u₂ v₁ v₂ : Fin 5 × Bool} (hnr : petersen.Adj n (0, false))
    (hmn : petersen.Adj m n) (hn0n : petersen.Adj n₀ n)
    (hu1m : petersen.Adj u₁ m) (hu2m : petersen.Adj u₂ m)
    (hv1n0 : petersen.Adj v₁ n₀) (hv2n0 : petersen.Adj v₂ n₀)
    (hmn0 : m ≠ n₀) (hu1n0 : u₁ ≠ n₀) (hu2n0 : u₂ ≠ n₀)
    (hm1 : 1 ≤ C m) (hn03 : 3 ≤ C n₀) (hsum : 6 ≤ C u₁ + C u₂ + C v₁ + C v₂) :
    petersen.PebblingReachable C (0, false) := by
  have hpush_m_n0 : ∀ {D : Fin 5 × Bool → ℕ}, 2 ≤ D m → 2 ≤ D n₀ →
      petersen.PebblingReachable D (0, false) := fun {D} hDm hDn0 ↦ by
    let D₁ := SimpleGraph.pebblingMove D m n
    let D₂ := SimpleGraph.pebblingMove D₁ n₀ n
    have hD1n0 : 2 ≤ D₁ n₀ := by
      dsimp only [D₁]
      rw [SimpleGraph.pebblingMove_apply_of_ne D hmn0.symm (petersen.ne_of_adj hn0n)]; exact hDn0
    have hD2n : 2 ≤ D₂ n := by
      dsimp only [D₂, D₁]
      rw [SimpleGraph.pebblingMove_apply_target, SimpleGraph.pebblingMove_apply_target]; omega
    exact SimpleGraph.pebblingReachable_iff_exists.mpr ⟨SimpleGraph.pebblingMove D₂ n (0, false),
      (PebblingSteps.single (SimpleGraph.pebblingStep_pebblingMove hmn hDm)).trans
        ((PebblingSteps.single (SimpleGraph.pebblingStep_pebblingMove hn0n hD1n0)).trans
          (PebblingSteps.single (SimpleGraph.pebblingStep_pebblingMove hnr hD2n))), by simp⟩
  have hpush_u : ∀ {u : Fin 5 × Bool}, petersen.Adj u m → u ≠ n₀ → 2 ≤ C u →
      petersen.PebblingReachable C (0, false) := fun {u} hum hun0 hu2 ↦ by
    let D := SimpleGraph.pebblingMove C u m
    have hDm : 2 ≤ D m := by dsimp only [D]; rw [SimpleGraph.pebblingMove_apply_target]; omega
    have hDn0 : 2 ≤ D n₀ := by
      dsimp only [D]; rw [SimpleGraph.pebblingMove_apply_of_ne C hun0.symm hmn0.symm]; omega
    exact (PebblingSteps.single (SimpleGraph.pebblingStep_pebblingMove hum hu2)).canReachTarget
      (hpush_m_n0 hDm hDn0)
  have hpush_v : ∀ {v : Fin 5 × Bool}, petersen.Adj v n₀ → 2 ≤ C v →
      petersen.PebblingReachable C (0, false) := fun {v} hvn0 hv2 ↦ by
    let D := SimpleGraph.pebblingMove C v n₀
    have hDn0 : 4 ≤ D n₀ := by dsimp only [D]; rw [SimpleGraph.pebblingMove_apply_target]; omega
    obtain ⟨D₁, hreach1, _, hD1n, _⟩ := PebblingSteps.transfer_mul hn0n 2 hDn0
    exact (PebblingSteps.single (SimpleGraph.pebblingStep_pebblingMove hvn0 hv2)).canReachTarget
      (SimpleGraph.pebblingReachable_iff_exists.mpr ⟨SimpleGraph.pebblingMove D₁ n (0, false),
        hreach1.trans (PebblingSteps.single
          (SimpleGraph.pebblingStep_pebblingMove hnr (by omega))), by simp⟩)
  by_cases hu1 : 2 ≤ C u₁
  · exact hpush_u hu1m hu1n0 hu1
  · by_cases hu2 : 2 ≤ C u₂
    · exact hpush_u hu2m hu2n0 hu2
    · by_cases hv1 : 2 ≤ C v₁
      · exact hpush_v hv1n0 hv1
      · exact hpush_v hv2n0 (by omega)

private lemma petersen_case3_pair {C : Fin 5 × Bool → ℕ}
    (n a b u₁a u₂a u₁b u₂b : Fin 5 × Bool) (hnr : petersen.Adj n (0, false))
    (han : petersen.Adj a n) (hbn : petersen.Adj b n)
    (hu1a : petersen.Adj u₁a a) (hu2a : petersen.Adj u₂a a)
    (hu1b : petersen.Adj u₁b b) (hu2b : petersen.Adj u₂b b)
    (hab : a ≠ b) (hu1ab : u₁a ≠ b) (hu2ab : u₂a ≠ b) (hu1ba : u₁b ≠ a) (hu2ba : u₂b ≠ a)
    (hpair : 4 ≤ C a + C b) (hrest : 10 ≤ C a + C b + C u₁a + C u₂a + C u₁b + C u₂b) :
    petersen.PebblingReachable C (0, false) := by
  have hpush4 : ∀ {x : Fin 5 × Bool}, petersen.Adj x n → 4 ≤ C x →
      petersen.PebblingReachable C (0, false) := fun {x} hxn hx4 ↦ by
    obtain ⟨D₁, hreach1, _, hD1n, _⟩ := PebblingSteps.transfer_mul hxn 2 hx4
    exact SimpleGraph.pebblingReachable_iff_exists.mpr ⟨SimpleGraph.pebblingMove D₁ n (0, false),
      hreach1.trans (PebblingSteps.single (SimpleGraph.pebblingStep_pebblingMove hnr (by omega))),
      by simp⟩
  by_cases ha4 : 4 ≤ C a
  · exact hpush4 han ha4
  · by_cases hb4 : 4 ≤ C b
    · exact hpush4 hbn hb4
    · by_cases ha2 : 2 ≤ C a
      · by_cases hb2 : 2 ≤ C b
        · let D₁ := SimpleGraph.pebblingMove C a n
          let D₂ := SimpleGraph.pebblingMove D₁ b n
          have hD1b : 2 ≤ D₁ b := by
            dsimp only [D₁]
            rw [SimpleGraph.pebblingMove_apply_of_ne C hab.symm (petersen.ne_of_adj hbn)]; exact hb2
          have hD2n : 2 ≤ D₂ n := by
            dsimp only [D₂, D₁]
            rw [SimpleGraph.pebblingMove_apply_target, SimpleGraph.pebblingMove_apply_target]; omega
          exact SimpleGraph.pebblingReachable_iff_exists.mpr
            ⟨SimpleGraph.pebblingMove D₂ n (0, false),
              (PebblingSteps.single (SimpleGraph.pebblingStep_pebblingMove han ha2)).trans
                ((PebblingSteps.single (SimpleGraph.pebblingStep_pebblingMove hbn hD1b)).trans
                  (PebblingSteps.single (SimpleGraph.pebblingStep_pebblingMove hnr hD2n))),
              by simp⟩
        · exact petersen_case3_skew hnr hbn han hu1b hu2b hu1a hu2a hab.symm hu1ba hu2ba
            (by omega) (by omega) (by omega)
      · exact petersen_case3_skew hnr han hbn hu1a hu2a hu1b hu2b hab hu1ab hu2ab
          (by omega) (by omega) (by omega)

private lemma petersen_root_zero_solvable {C : Fin 5 × Bool → ℕ}
    (hC : SimpleGraph.pebblingSize C = 10) :
    petersen.PebblingReachable C (0, false) := by
  have hdir : ∀ s : Fin 5 × Bool, petersen.Adj s (0, false) → 2 ≤ C s →
      petersen.PebblingReachable C (0, false) := fun s hs h2 ↦
    SimpleGraph.pebblingReachable_iff_exists.mpr ⟨SimpleGraph.pebblingMove C s (0, false),
      PebblingSteps.single (SimpleGraph.pebblingStep_pebblingMove hs h2), by simp⟩
  by_cases hr0 : 1 ≤ C (0, false)
  · exact SimpleGraph.canReachTarget_of_le hr0
  · by_cases hs1 : 2 ≤ C (1, false)
    · exact hdir (1, false) (by simp) hs1
    · by_cases hs4 : 2 ≤ C (4, false)
      · exact hdir (4, false) (by simp) hs4
      · by_cases hst : 2 ≤ C (0, true)
        · exact hdir (0, true) (by simp) hst
        · have hsum := petersen_pebblingSize_eq C; rw [hC] at hsum
          by_cases h1 : C (1, false) = 1
          · let fr := mkC5Hom (0, false) (4, false) (3, false) (3, true) (0, true)
              (by simp) (by simp) (by simp) (by simp) (by simp)
            let fs := mkC5Hom (1, false) (2, false) (2, true) (4, true) (1, true)
              (by simp) (by simp) (by simp) (by simp) (by simp)
            exact petersen_case2_neighbor (by simp) h1 fr fs (mkC5Hom_inj (by decide))
              (mkC5Hom_inj (by decide)) rfl rfl (by
                dsimp only [fr, fs]; rw [mkC5Hom_sum, mkC5Hom_sum]; omega)
          · by_cases h4 : C (4, false) = 1
            · let fr := mkC5Hom (0, false) (1, false) (2, false) (2, true) (0, true)
                (by simp) (by simp) (by simp) (by simp) (by simp)
              let fs := mkC5Hom (4, false) (3, false) (3, true) (1, true) (4, true)
                (by simp) (by simp) (by simp) (by simp) (by simp)
              exact petersen_case2_neighbor (by simp) h4 fr fs (mkC5Hom_inj (by decide))
                (mkC5Hom_inj (by decide)) rfl rfl (by
                  dsimp only [fr, fs]; rw [mkC5Hom_sum, mkC5Hom_sum]; omega)
            · by_cases ht : C (0, true) = 1
              · let fr := mkC5Hom (0, false) (1, false) (2, false) (3, false) (4, false)
                  (by simp) (by simp) (by simp) (by simp) (by simp)
                let fs := mkC5Hom (0, true) (2, true) (4, true) (1, true) (3, true)
                  (by simp) (by simp) (by simp) (by simp) (by simp)
                exact petersen_case2_neighbor (by simp) ht fr fs (mkC5Hom_inj (by decide))
                  (mkC5Hom_inj (by decide)) rfl rfl (by
                    dsimp only [fr, fs]; rw [mkC5Hom_sum, mkC5Hom_sum]; omega)
              · by_cases hp1 : 4 ≤ C (2, false) + C (1, true)
                · exact petersen_case3_pair (1, false) (2, false) (1, true) (3, false) (2, true)
                    (3, true) (4, true) (by simp) (by simp) (by simp) (by simp) (by simp)
                    (by simp) (by simp) (by decide) (by decide) (by decide) (by decide) (by decide)
                    hp1 (by omega)
                · by_cases hp2 : 4 ≤ C (3, false) + C (4, true)
                  · exact petersen_case3_pair (4, false) (3, false) (4, true) (2, false) (3, true)
                      (1, true) (2, true) (by simp) (by simp) (by simp) (by simp) (by simp)
                      (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
                      (by decide) hp2 (by omega)
                  · exact petersen_case3_pair (0, true) (2, true) (3, true) (4, true) (2, false)
                      (1, true) (3, false) (by simp) (by simp) (by simp) (by simp) (by simp)
                      (by simp) (by simp) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by omega) (by omega)

/-- Exact pebbling number of the Petersen graph: `π(P) = 10`. -/
theorem petersen_pebbling_eq_ten : petersen.pebblingNumber = 10 := by
  refine le_antisymm ?_ ?_
  · refine SimpleGraph.pebblingNumber_le_coe_iff.mpr
      (SimpleGraph.isPebblingUniversal_iff_forall_isRootPebblingUniversal.mpr fun r ↦
        SimpleGraph.isRootPebblingUniversal_iff_forall.mpr fun C hC ↦ ?_)
    obtain ⟨e, her⟩ := petersen_vertexTransitive r (0, false)
    have hcnt : SimpleGraph.pebblingSize (C ∘ e.symm) = 10 := by
      change SimpleGraph.pebblingSize (C ∘ e.symm.toEquiv) = 10
      rw [SimpleGraph.pebblingSize_comp_equiv e.symm.toEquiv]; exact hC
    have hsol := petersen_root_zero_solvable hcnt
    rw [← her] at hsol
    exact (e.pebblingReachable_iff).mp hsol
  · simpa [petersen_order] using pebbling_number_ge_order petersen

end PetersenPebbling

section Table15Counterexample

/-- Table 15 odd-cycle formula discrepancy witness: at `k = 2` (`C_5`), the typographical
formula `2 * ⌊(2 * k + 1) / 3⌋ + 1` evaluates to `3`, whereas `π(C_5) = 5`. -/
theorem table15_odd_cycle_typo_counterexample :
    2 * ((2 * 2 + 1) / 3) + 1 = 3 ∧
      ((3 : ℕ∞) ≠ (cycleGraph 5).pebblingNumber) := by
  refine ⟨by decide, ?_⟩; rw [cycle_five_pebbling_eq_five]; decide

end Table15Counterexample

section HypercubePebbling

private lemma axis_reduce (P₀ Q₀ P₁ Q₁ S₁ e₁ M : ℕ)
    (hQ₀ : Q₀ ≤ P₀) (hQ₁ : Q₁ ≤ 2 * M) (heQ : e₁ ≤ Q₁) (heS : e₁ ≤ S₁)
    (hP₁ : P₁ + e₁ = 2 * S₁ + Q₁) (hsum : 8 * M + 1 ≤ P₀ + Q₀ + P₁ + Q₁)
    (hf2 : 2 * M ≤ P₀ → P₁ + Q₁ ≤ 4 * M) (hf3 : P₀ + S₁ + Q₀ ≤ 4 * M)
    (hf4 : 2 * M - P₀ ≤ S₁ →
      (P₁ - 2 * (2 * M - P₀)) + (Q₁ - (2 * M - P₀ - (S₁ - e₁))) ≤ 4 * M) :
    P₀ < 2 * M ∧ 2 * M ≤ P₀ + S₁ ∧ P₁ + Q₁ + 3 * P₀ + S₁ ≤ 10 * M + e₁ := by
  have hP₀ : P₀ < 2 * M := by
    by_contra hge; have h1 := hf2 (Nat.le_of_not_lt hge); linarith only [hsum, hf3, h1]
  have hPS : 2 * M ≤ P₀ + S₁ := by
    by_contra hlt
    have hlt' : P₀ + S₁ + 1 ≤ 2 * M := Nat.lt_of_not_le hlt
    linarith only [hsum, hQ₀, hQ₁, hP₁, hlt']
  have hneed : 2 * M - P₀ ≤ S₁ := Nat.sub_le_of_le_add (by rw [add_comm]; exact hPS)
  have h4 := hf4 hneed; clear hf2 hf3 hf4
  have hsub1 : 2 * M - P₀ + P₀ = 2 * M := Nat.sub_add_cancel hP₀.le
  have hsub2 : S₁ - e₁ + e₁ = S₁ := Nat.sub_add_cancel heS
  have hloss : S₁ - e₁ < 2 * M - P₀ := by
    by_contra hge
    have hsub0 : 2 * M - P₀ - (S₁ - e₁) = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hge)
    rw [hsub0, Nat.sub_zero] at h4
    have hP1_ge : 2 * (2 * M - P₀) ≤ P₁ := by
      have : 2 * M - P₀ ≤ S₁ - e₁ := Nat.le_of_not_lt hge; linarith only [this, hP₁, hsub2]
    have hP1_sub : P₁ - 2 * (2 * M - P₀) + 2 * (2 * M - P₀) = P₁ := Nat.sub_add_cancel hP1_ge
    linarith only [hsum, hQ₀, h4, hP1_sub, hsub1]
  have hle_loss : 2 * M - P₀ - (S₁ - e₁) ≤ Q₁ := by omega
  have hle_P1 : 2 * (2 * M - P₀) ≤ P₁ := by omega
  refine ⟨hP₀, hPS, by omega⟩

private lemma not_sub_add_sub_le (M p₁ q₁ p₀ p₂ S₃ : ℕ) (hP0 : p₀ + p₂ < 2 * M)
    (h : S₃ < (2 * M + 1 - p₁ - q₁) + (2 * M - p₀ - p₂)) :
    (p₁ + q₁ ≤ 2 * M → p₀ + p₂ + p₁ + q₁ + S₃ ≤ 4 * M) ∧
    (¬ p₁ + q₁ ≤ 2 * M → p₀ + p₂ + S₃ + 1 ≤ 2 * M) := by
  constructor <;> intro ha <;> omega

private lemma quad_case_split (M : ℕ) (q₀ q₁ q₂ q₃ e₀ e₁ e₂ e₃ S₀ S₁ S₂ S₃ : ℕ)
    (_hq₀ : q₀ ≤ M) (hq₁ : q₁ ≤ M) (hq₂ : q₂ ≤ M) (hq₃ : q₃ ≤ M)
    (_heq₀ : e₀ ≤ q₀) (heq₁ : e₁ ≤ q₁) (heq₂ : e₂ ≤ q₂) (heq₃ : e₃ ≤ q₃)
    (hes₀ : e₀ ≤ S₀) (hes₁ : e₁ ≤ S₁) (hes₂ : e₂ ≤ S₂) (hes₃ : e₃ ≤ S₃) :
    let p₀ := 2 * S₀ + q₀ - e₀
    let p₁ := 2 * S₁ + q₁ - e₁
    let p₂ := 2 * S₂ + q₂ - e₂
    let p₃ := 2 * S₃ + q₃ - e₃
    8 * M < p₀ + p₁ + p₂ + p₃ + (q₀ + q₁ + q₂ + q₃) →
    (4 * M < p₀ + p₂ + (q₀ + q₂)) ∨
    (2 * M ≤ p₀ + p₂ ∧ 4 * M < p₁ + p₃ + (q₁ + q₃)) ∨
    (4 * M < p₀ + p₂ + (S₁ + S₃) + (q₀ + q₂)) ∨
    (2 * M - (p₀ + p₂) ≤ S₁ + S₃ ∧
      4 * M < (p₁ + p₃ - 2 * (2 * M - (p₀ + p₂))) +
        (q₁ + q₃ - (2 * M - (p₀ + p₂) - (S₁ + S₃ - (e₁ + e₃))))) ∨
    (4 * M < p₀ + p₁ + (q₀ + q₁)) ∨
    (2 * M ≤ p₀ + p₁ ∧ 4 * M < p₂ + p₃ + (q₂ + q₃)) ∨
    (4 * M < p₀ + p₁ + (S₂ + S₃) + (q₀ + q₁)) ∨
    (2 * M - (p₀ + p₁) ≤ S₂ + S₃ ∧
      4 * M < (p₂ + p₃ - 2 * (2 * M - (p₀ + p₁))) +
        (q₂ + q₃ - (2 * M - (p₀ + p₁) - (S₂ + S₃ - (e₂ + e₃))))) ∨
    ((2 * M + 1 - p₁ - q₁) + (2 * M - p₀ - p₂) ≤ S₃) ∨
    ((2 * M + 1 - p₂ - q₂) + (2 * M - p₀ - p₁) ≤ S₃) := by
  intro p₀ p₁ p₂ p₃ hsum
  have hp₀ : p₀ + e₀ = 2 * S₀ + q₀ := Nat.sub_add_cancel (by linarith only [hes₀])
  have hp₁ : p₁ + e₁ = 2 * S₁ + q₁ := Nat.sub_add_cancel (by linarith only [hes₁])
  have hp₂ : p₂ + e₂ = 2 * S₂ + q₂ := Nat.sub_add_cancel (by linarith only [hes₂])
  have hp₃ : p₃ + e₃ = 2 * S₃ + q₃ := Nat.sub_add_cancel (by linarith only [hes₃])
  clear_value p₀ p₁ p₂ p₃
  have hqp0 : q₀ ≤ p₀ := by linarith only [hp₀, hes₀]
  have hqp2 : q₂ ≤ p₂ := by linarith only [hp₂, hes₂, heq₂]
  have hqp1 : q₁ ≤ p₁ := by linarith only [hp₁, hes₁, heq₁]
  by_contra hno; push Not at hno
  rcases hno with ⟨_, h02, h03, h04, _, h12, h13, h14, h21, h22⟩
  have hax0 := axis_reduce (p₀ + p₂) (q₀ + q₂) (p₁ + p₃) (q₁ + q₃) (S₁ + S₃) (e₁ + e₃) M
    (add_le_add hqp0 hqp2) (by linarith only [hq₁, hq₃])
    (add_le_add heq₁ heq₃) (add_le_add hes₁ hes₃)
    (by linarith only [hp₁, hp₃]) (by linarith only [hsum]) h02 h03 (fun h ↦ h04 h)
  have hax1 := axis_reduce (p₀ + p₁) (q₀ + q₁) (p₂ + p₃) (q₂ + q₃) (S₂ + S₃) (e₂ + e₃) M
    (add_le_add hqp0 hqp1) (by linarith only [hq₂, hq₃])
    (add_le_add heq₂ heq₃) (add_le_add hes₂ hes₃)
    (by linarith only [hp₂, hp₃]) (by linarith only [hsum]) h12 h13 (fun h ↦ h14 h)
  rcases hax0 with ⟨hP0_lt, _, hax0_ineq⟩
  rcases hax1 with ⟨hP1_lt, _, hax1_ineq⟩
  have h21c := not_sub_add_sub_le M p₁ q₁ p₀ p₂ S₃ hP0_lt h21
  have h22c := not_sub_add_sub_le M p₂ q₂ p₀ p₁ S₃ hP1_lt h22
  clear h02 h03 h04 h12 h13 h14 h21 h22
  by_cases ha : p₁ + q₁ ≤ 2 * M <;> by_cases hb : p₂ + q₂ ≤ 2 * M
  · have := h21c.1 ha; have := h22c.1 hb; linarith
  · have := h21c.1 ha; have := h22c.2 hb; linarith
  · have := h21c.2 ha; have := h22c.1 hb; linarith
  · have := h21c.2 ha; have := h22c.2 hb; linarith

private def posCard {V : Type*} [Fintype V] (C : V → ℕ) : ℕ :=
  (Finset.univ.filter fun v ↦ 0 < C v).card

private def pairSum {V : Type*} [Fintype V] (C : V → ℕ) : ℕ :=
  ∑ v : V, C v / 2

private def evenPosCard {V : Type*} [Fintype V] (C : V → ℕ) : ℕ :=
  (Finset.univ.filter fun v ↦ 0 < C v ∧ C v % 2 = 0).card

private lemma posCard_le_card {V : Type*} [Fintype V] (C : V → ℕ) : posCard C ≤ Fintype.card V := by
  simpa [posCard] using Finset.card_filter_le (Finset.univ : Finset V) (fun v ↦ 0 < C v)

private lemma posCard_le_pebblingSize {V : Type*} [Fintype V] (C : V → ℕ) :
    posCard C ≤ SimpleGraph.pebblingSize C := by
  rw [posCard, Finset.card_filter, SimpleGraph.pebblingSize_def]
  exact Finset.sum_le_sum fun v _ ↦ by split_ifs with h <;> omega

private lemma evenPosCard_le_posCard {V : Type*} [Fintype V] (C : V → ℕ) :
    evenPosCard C ≤ posCard C := by
  refine Finset.card_le_card fun v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv.1

private lemma evenPosCard_le_pairSum {V : Type*} [Fintype V] (C : V → ℕ) :
    evenPosCard C ≤ pairSum C := by
  rw [evenPosCard, Finset.card_filter, pairSum]
  exact Finset.sum_le_sum fun v _ ↦ by split_ifs with h <;> omega

private lemma pebblingSize_add_evenPosCard {V : Type*} [Fintype V] (C : V → ℕ) :
    SimpleGraph.pebblingSize C + evenPosCard C = 2 * pairSum C + posCard C := by
  rw [SimpleGraph.pebblingSize_def, evenPosCard, posCard, pairSum, Finset.card_filter,
    Finset.card_filter, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> omega

private lemma posCard_mono {V : Type*} [Fintype V] {C₁ C₂ : V → ℕ} (h : ∀ v, C₁ v ≤ C₂ v) :
    posCard C₁ ≤ posCard C₂ := by
  refine Finset.card_le_card fun v hv ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
  exact lt_of_lt_of_le hv (h v)

private lemma posCard_comp_equiv {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (C : W → ℕ) : posCard (C ∘ e) = posCard C := by
  dsimp only [posCard]; exact Finset.card_equiv e fun _ ↦ by simp

private lemma matchingPush_subset {V W : Type*} {H : SimpleGraph W} {f₀ f₁ : V → W}
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁)
    (hdisj : ∀ u v : V, f₁ u ≠ f₀ v) (hadj : ∀ v : V, H.Adj (f₁ v) (f₀ v))
    (S : Finset V) (g : V → ℕ) (D : W → ℕ) (hg : ∀ v ∈ S, 2 * g v ≤ D (f₁ v)) :
    ∃ D' : W → ℕ, H.PebblingSteps D D' ∧
      (∀ v ∈ S, D' (f₁ v) = D (f₁ v) - 2 * g v) ∧
      (∀ v ∈ S, D' (f₀ v) = D (f₀ v) + g v) ∧
      (∀ w : W, (∀ v ∈ S, w ≠ f₁ v ∧ w ≠ f₀ v) → D' w = D w) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨D, PebblingSteps.refl D, by simp, by simp, fun _ _ ↦ rfl⟩
  | @insert v S hv ih =>
    obtain ⟨D₁, hreach1, h1, h0, hout⟩ := ih fun u hu ↦ hg u (Finset.mem_insert_of_mem hu)
    have hD1v1 : D₁ (f₁ v) = D (f₁ v) := hout (f₁ v) fun u hu ↦
      ⟨fun heq ↦ hv (hf₁ heq ▸ hu), fun heq ↦ hdisj v u heq⟩
    have hD1v0 : D₁ (f₀ v) = D (f₀ v) := hout (f₀ v) fun u hu ↦
      ⟨fun heq ↦ hdisj u v heq.symm, fun heq ↦ hv (hf₀ heq ▸ hu)⟩
    have hle : 2 * g v ≤ D₁ (f₁ v) := by
      rw [hD1v1]; exact hg v (Finset.mem_insert_self v S)
    obtain ⟨D₂, hreach2, h21, h20, h2out⟩ := PebblingSteps.transfer_mul (hadj v) (g v) hle
    refine ⟨D₂, hreach1.trans hreach2, ?_, ?_, ?_⟩
    · intro u hu; rcases Finset.mem_insert.mp hu with rfl | huS
      · omega
      · rw [h2out (f₁ u) (fun heq ↦ hv (hf₁ heq ▸ huS)) (hdisj u v), h1 u huS]
    · intro u hu; rcases Finset.mem_insert.mp hu with rfl | huS
      · rw [h20, hD1v0]
      · rw [h2out (f₀ u) (fun heq ↦ hdisj v u heq.symm) (fun heq ↦ hv (hf₀ heq ▸ huS)), h0 u huS]
    · intro w hw; have hwv := hw v (Finset.mem_insert_self v S)
      rw [h2out w hwv.1 hwv.2]; exact hout w fun u huS ↦ hw u (Finset.mem_insert_of_mem huS)

private lemma fullMatchingPush {V W : Type*} [Fintype V] {H : SimpleGraph W} {f₀ f₁ : V → W}
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁)
    (hdisj : ∀ u v : V, f₁ u ≠ f₀ v) (hadj : ∀ v : V, H.Adj (f₁ v) (f₀ v)) (D : W → ℕ) :
    ∃ D' : W → ℕ, H.PebblingSteps D D' ∧
      SimpleGraph.pebblingSize (D' ∘ f₀) = SimpleGraph.pebblingSize (D ∘ f₀) + pairSum (D ∘ f₁) ∧
      posCard (D ∘ f₀) ≤ posCard (D' ∘ f₀) := by
  let g : V → ℕ := fun v ↦ D (f₁ v) / 2
  obtain ⟨D', hreach, _, h0, _⟩ :=
    matchingPush_subset hf₀ hf₁ hdisj hadj Finset.univ g D (fun v _ ↦ by dsimp [g]; omega)
  have h0' : ∀ v : V, D' (f₀ v) = D (f₀ v) + g v := fun v ↦ h0 v (Finset.mem_univ v)
  refine ⟨D', hreach, ?_, posCard_mono fun v ↦ by dsimp [Function.comp]; rw [h0' v]; omega⟩
  simp only [SimpleGraph.pebblingSize_def, Function.comp_apply, h0', Finset.sum_add_distrib,
    pairSum, g]

private lemma optimalMatchingPush {V W : Type*} [Fintype V] {H : SimpleGraph W} {f₀ f₁ : V → W}
    (hf₀ : Function.Injective f₀) (hf₁ : Function.Injective f₁)
    (hdisj : ∀ u v : V, f₁ u ≠ f₀ v) (hadj : ∀ v : V, H.Adj (f₁ v) (f₀ v))
    (D : W → ℕ) {k : ℕ} (hk : k ≤ pairSum (D ∘ f₁)) :
    ∃ D' : W → ℕ, H.PebblingSteps D D' ∧
      SimpleGraph.pebblingSize (D' ∘ f₀) = SimpleGraph.pebblingSize (D ∘ f₀) + k ∧
      SimpleGraph.pebblingSize (D' ∘ f₁) = SimpleGraph.pebblingSize (D ∘ f₁) - 2 * k ∧
      posCard (D ∘ f₁) - (k - (pairSum (D ∘ f₁) - evenPosCard (D ∘ f₁))) ≤ posCard (D' ∘ f₁) := by
  classical
  let C₁ : V → ℕ := D ∘ f₁
  change k ≤ pairSum C₁ at hk
  let free : V → ℕ := fun v ↦ (C₁ v - 1) / 2
  let remCap : V → ℕ := fun v ↦ C₁ v / 2 - (C₁ v - 1) / 2
  have hrem_cnt : SimpleGraph.pebblingSize remCap = evenPosCard C₁ := by
    rw [SimpleGraph.pebblingSize_def, evenPosCard, Finset.card_filter]
    exact Finset.sum_congr rfl fun v _ ↦ by dsimp only [remCap, C₁]; split_ifs <;> omega
  have hfree_sum : SimpleGraph.pebblingSize free + evenPosCard C₁ = pairSum C₁ := by
    rw [← hrem_cnt, SimpleGraph.pebblingSize_def, SimpleGraph.pebblingSize_def,
      ← Finset.sum_add_distrib, pairSum]
    exact Finset.sum_congr rfl fun v _ ↦ by dsimp only [free, remCap]; omega
  have hex_g : ∃ g : V → ℕ, (∀ v, 2 * g v ≤ C₁ v) ∧ SimpleGraph.pebblingSize g = k ∧
      posCard C₁ - (k - (pairSum C₁ - evenPosCard C₁)) ≤ posCard (fun v ↦ C₁ v - 2 * g v) := by
    by_cases hkf : k ≤ SimpleGraph.pebblingSize free
    · obtain ⟨g, hgf, hgk⟩ := SimpleGraph.exists_le_pebblingSize_eq hkf
      refine ⟨g, fun v ↦ by have := hgf v; dsimp [free] at this; omega, hgk, ?_⟩
      refine le_trans (Nat.sub_le _ _) (Finset.card_le_card fun v hv ↦ ?_)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      have := hgf v; dsimp only [free] at this; omega
    · have hk_gt : SimpleGraph.pebblingSize free < k := Nat.lt_of_not_le hkf
      let m : ℕ := k - SimpleGraph.pebblingSize free
      obtain ⟨h, hhr, hhm⟩ := SimpleGraph.exists_le_pebblingSize_eq (by omega : m ≤
        SimpleGraph.pebblingSize remCap)
      let g : V → ℕ := free + h
      refine ⟨g, fun v ↦ by have := hhr v; dsimp [g, free, remCap] at this ⊢; omega,
        by simp [g, SimpleGraph.pebblingSize_add, hhm, m]; omega, ?_⟩
      have hcover : (Finset.univ.filter fun v ↦ 0 < C₁ v) ⊆
          (Finset.univ.filter fun v ↦ 0 < C₁ v - 2 * g v) ∪
            (Finset.univ.filter fun v ↦ 0 < h v) := fun v hv ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hv ⊢
        by_cases hv0 : h v = 0
        · left; dsimp only [g, free]; rw [Pi.add_apply, hv0, add_zero]; omega
        · right; omega
      have hcard_le := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
      have hh_le : (Finset.univ.filter fun v ↦ 0 < h v).card ≤ m := by
        rw [← hhm, SimpleGraph.pebblingSize_def, Finset.card_filter]
        exact Finset.sum_le_sum fun v _ ↦ by split_ifs <;> omega
      have hm_eq : m = k - (pairSum C₁ - evenPosCard C₁) := by omega
      dsimp only [posCard]; omega
  obtain ⟨g, hg2, hgk, hpos_bd⟩ := hex_g
  obtain ⟨D', hreach, h1, h0, _⟩ :=
    matchingPush_subset hf₀ hf₁ hdisj hadj Finset.univ g D (fun v _ ↦ hg2 v)
  have h1' : ∀ v : V, D' (f₁ v) = D (f₁ v) - 2 * g v := fun v ↦ h1 v (Finset.mem_univ v)
  have h0' : ∀ v : V, D' (f₀ v) = D (f₀ v) + g v := fun v ↦ h0 v (Finset.mem_univ v)
  refine ⟨D', hreach, ?_, ?_, ?_⟩
  · simp only [SimpleGraph.pebblingSize_def, Function.comp_apply, h0', Finset.sum_add_distrib]
    rw [← SimpleGraph.pebblingSize_def g, hgk]
  · simp only [SimpleGraph.pebblingSize_def, Function.comp_apply, h1']
    have hsub : ∑ v : V, (D (f₁ v) - 2 * g v) + 2 * ∑ v : V, g v = ∑ v : V, D (f₁ v) := by
      have h2g : ∀ v : V, 2 * g v ≤ D (f₁ v) := hg2
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ ?_; have := h2g v; omega
    have hsum_sub : ∑ v : V, (D (f₁ v) - 2 * g v) = (∑ v : V, D (f₁ v)) - 2 * ∑ v : V, g v := by
      omega
    rw [hsum_sub, ← SimpleGraph.pebblingSize_def g, hgk]
  · have hcomp : (D' ∘ f₁) = fun v ↦ C₁ v - 2 * g v := funext fun v ↦ h1' v
    rw [hcomp]; exact hpos_bd

private lemma xor_eq_xor_iff (a b c : Bool) : xor a c = xor b c ↔ a = b := by
  cases a <;> cases b <;> cases c <;> decide

private def xorIso {d : ℕ} (r : Fin d → Bool) : hypercubeGraph d ≃g hypercubeGraph d where
  toFun x := fun i ↦ xor (x i) (r i)
  invFun x := fun i ↦ xor (x i) (r i)
  left_inv x := by funext i; cases hx : x i <;> cases hr : r i <;> simp [hx, hr]
  right_inv x := by funext i; cases hx : x i <;> cases hr : r i <;> simp [hx, hr]
  map_rel_iff' := by simp only [hypercubeGraph_adj, Equiv.coe_fn_mk, ne_eq, xor_eq_xor_iff,
    implies_true]

private def zeroVec (d : ℕ) : Fin d → Bool := fun _ ↦ false

private lemma xorIso_apply_self {d : ℕ} (r : Fin d → Bool) : xorIso r r = zeroVec d := by
  funext i; dsimp [xorIso, zeroVec]; cases r i <;> rfl

private def halfEmb0 (d : ℕ) (b : Bool) : hypercubeGraph d →g hypercubeGraph (d + 1) where
  toFun x := Fin.cons b x
  map_rel' {x y} h := by
    rw [hypercubeGraph_adj] at h ⊢
    obtain ⟨i, hne, heq⟩ := h
    refine ⟨i.succ, by simpa using hne, fun j hj ↦ ?_⟩
    cases j using Fin.cases with
    | zero => rfl
    | succ k => simpa using heq k fun hk ↦ hj (congrArg Fin.succ hk)

private lemma halfEmb0_apply (d : ℕ) (b : Bool) (x : Fin d → Bool) :
    halfEmb0 d b x = Fin.cons b x := rfl

private lemma halfEmb0_inj (d : ℕ) (b : Bool) : Function.Injective (halfEmb0 d b) :=
  fun _ _ h ↦ funext fun i ↦ congrFun h i.succ

private lemma halfEmb0_disj (d : ℕ) (u v : Fin d → Bool) :
    halfEmb0 d true u ≠ halfEmb0 d false v := fun h ↦ by
  have := congrFun h 0; simp [halfEmb0_apply] at this

private lemma halfEmb0_adj (d : ℕ) (x : Fin d → Bool) :
    (hypercubeGraph (d + 1)).Adj (halfEmb0 d true x) (halfEmb0 d false x) := by
  rw [hypercubeGraph_adj]; refine ⟨0, by simp [halfEmb0_apply], fun j hj ↦ ?_⟩
  cases j using Fin.cases with | zero => exact absurd rfl hj | succ k => rfl

private lemma sum_halfEmb0 {d : ℕ} (f : (Fin (d + 1) → Bool) → ℕ) :
    ∑ w : Fin (d + 1) → Bool, f w =
      (∑ x : Fin d → Bool, f (halfEmb0 d false x)) +
        (∑ x : Fin d → Bool, f (halfEmb0 d true x)) := by
  let e : Bool × (Fin d → Bool) ≃ (Fin (d + 1) → Bool) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2, invFun := fun w ↦ (w 0, Fin.tail w),
      left_inv := fun ⟨b, x⟩ ↦ by ext <;> simp, right_inv := Fin.cons_self_tail }
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl), Fintype.sum_prod_type,
    Fintype.sum_bool]
  dsimp [e, halfEmb0_apply]; rw [add_comm]

private def swap01 (m : ℕ) : hypercubeGraph (m + 2) ≃g hypercubeGraph (m + 2) where
  toFun x := x ∘ Equiv.swap (0 : Fin (m + 2)) 1
  invFun x := x ∘ Equiv.swap (0 : Fin (m + 2)) 1
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp
  map_rel_iff' {x y} := by
    simp only [hypercubeGraph_adj, Equiv.coe_fn_mk, Function.comp_apply]
    constructor <;> rintro ⟨i, hne, heq⟩
    · refine ⟨Equiv.swap 0 1 i, by simpa using hne, fun j hj ↦ ?_⟩
      simpa using heq (Equiv.swap 0 1 j) fun h ↦ hj (by simpa using congrArg (Equiv.swap 0 1) h)
    · refine ⟨Equiv.swap 0 1 i, by simpa using hne, fun j hj ↦ ?_⟩
      exact heq (Equiv.swap 0 1 j) fun h ↦
        hj ((Equiv.swap (0 : Fin (m + 2)) 1).injective (by simpa using h))

private def quadEmb (m : ℕ) (b₀ b₁ : Bool) : hypercubeGraph m →g hypercubeGraph (m + 2) :=
  (halfEmb0 (m + 1) b₀).comp (halfEmb0 m b₁)

private lemma quadEmb_apply (m : ℕ) (b₀ b₁ : Bool) (x : Fin m → Bool) :
    quadEmb m b₀ b₁ x = Fin.cons b₀ (Fin.cons b₁ x) := rfl

private lemma quadEmb_inj (m : ℕ) (b₀ b₁ : Bool) : Function.Injective (quadEmb m b₀ b₁) :=
  (halfEmb0_inj (m + 1) b₀).comp (halfEmb0_inj m b₁)

private lemma quadEmb_disj {m : ℕ} {a₀ a₁ b₀ b₁ : Bool} (hne : (a₀, a₁) ≠ (b₀, b₁))
    (u v : Fin m → Bool) : quadEmb m a₀ a₁ u ≠ quadEmb m b₀ b₁ v := fun h ↦
  hne (Prod.ext (by simpa [quadEmb_apply] using congrFun h 0)
    (by simpa [quadEmb_apply] using congrFun h 1))

private lemma swap01_quadEmb (m : ℕ) (b₀ b₁ : Bool) (x : Fin m → Bool) :
    swap01 m (quadEmb m b₀ b₁ x) = quadEmb m b₁ b₀ x := funext fun j ↦ by
  dsimp [swap01, quadEmb_apply]
  cases j using Fin.cases with
  | zero => rfl
  | succ k => cases k using Fin.cases with
    | zero => rfl
    | succ l =>
      have hne0 : l.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
      have hne1 : l.succ.succ ≠ (1 : Fin (m + 2)) := fun h ↦ Fin.succ_ne_zero l (Fin.succ_inj.mp h)
      rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]; rfl

private lemma swap01_zeroVec (m : ℕ) : swap01 m (zeroVec (m + 2)) = zeroVec (m + 2) := rfl

private lemma quadEmb_adj_0 {m : ℕ} (b₁ : Bool) (x : Fin m → Bool) :
    (hypercubeGraph (m + 2)).Adj (quadEmb m true b₁ x) (quadEmb m false b₁ x) :=
  halfEmb0_adj (m + 1) (halfEmb0 m b₁ x)

private lemma quadEmb_adj_1 {m : ℕ} (b₀ : Bool) (x : Fin m → Bool) :
    (hypercubeGraph (m + 2)).Adj (quadEmb m b₀ true x) (quadEmb m b₀ false x) := by
  simpa [swap01_quadEmb] using (swap01 m).map_rel_iff.mpr (quadEmb_adj_0 b₀ x)

private lemma sum_quad_half0 {m : ℕ} (b₀ : Bool) (f : (Fin (m + 2) → Bool) → ℕ) :
    ∑ y : Fin (m + 1) → Bool, f (halfEmb0 (m + 1) b₀ y) =
      (∑ x : Fin m → Bool, f (quadEmb m b₀ false x)) +
        (∑ x : Fin m → Bool, f (quadEmb m b₀ true x)) :=
  sum_halfEmb0 fun y ↦ f (halfEmb0 (m + 1) b₀ y)

private lemma disjoint_pair_two_pebble {V₁ V₂ W : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H : SimpleGraph W}
    (f₁ : G₁ →g H) (f₂ : G₂ →g H) (hf₁ : Function.Injective f₁) (hf₂ : Function.Injective f₂)
    (hdisj : ∀ u : V₁, ∀ v : V₂, f₁ u ≠ f₂ v) {r₁ : V₁} {r₂ : V₂} {r : W}
    (hadj_r : H.Adj (f₁ r₁) r) (hr₂ : f₂ r₂ = r) {C : W → ℕ}
    (h1 : ∃ D₁ : V₁ → ℕ, G₁.PebblingSteps (C ∘ f₁) D₁ ∧ 2 ≤ D₁ r₁)
    (h2 : G₂.PebblingReachable (C ∘ f₂) r₂) :
    ∃ C' : W → ℕ, H.PebblingSteps C C' ∧ 2 ≤ C' r := by
  classical
  obtain ⟨D₁, hreach1, hD1r⟩ := h1
  obtain ⟨D₂, hreach2, hD2r⟩ := SimpleGraph.pebblingReachable_iff_exists.mp h2
  obtain ⟨D', hr', hD'r2, hD'out⟩ := pebblingSteps_lift_of_injHom f₂ hf₂ C hreach2
  have hcomp1 : D' ∘ f₁ = C ∘ f₁ := funext fun u ↦ hD'out (f₁ u) fun ⟨v, hv⟩ ↦ hdisj u v hv.symm
  obtain ⟨D'', hr'', hD''r1, hD''out⟩ := pebblingSteps_lift_of_injHom f₁ hf₁ D' (hcomp1 ▸ hreach1)
  have hD''r : 1 ≤ D'' r := by
    rw [hD''out r (fun ⟨u, hu⟩ ↦ hdisj u r₂ (hu.trans hr₂.symm)), ← hr₂, hD'r2]; exact hD2r
  have hD''r1' : 2 ≤ D'' (f₁ r₁) := by rw [hD''r1]; exact hD1r
  refine ⟨SimpleGraph.pebblingMove D'' (f₁ r₁) r,
    hr'.trans (hr''.trans (PebblingSteps.single
      (SimpleGraph.pebblingStep_pebblingMove hadj_r hD''r1'))), ?_⟩
  rw [SimpleGraph.pebblingMove_apply_target]; omega

private def chungProp (d : ℕ) : Prop :=
  (∀ C : (Fin d → Bool) → ℕ, 2 ^ d ≤ SimpleGraph.pebblingSize C →
    (hypercubeGraph d).IsPebblingSolvable C) ∧
  (∀ C : (Fin d → Bool) → ℕ, 2 * 2 ^ d < SimpleGraph.pebblingSize C + posCard C →
    ∀ r : Fin d → Bool, ∃ C' : (Fin d → Bool) → ℕ,
      (hypercubeGraph d).PebblingSteps C C' ∧ 2 ≤ C' r)

private lemma chungProp_zero_iff (d : ℕ)
    (h1 : ∀ C : (Fin d → Bool) → ℕ, 2 ^ d ≤ SimpleGraph.pebblingSize C →
      (hypercubeGraph d).PebblingReachable C (zeroVec d))
    (h2 : ∀ C : (Fin d → Bool) → ℕ, 2 * 2 ^ d < SimpleGraph.pebblingSize C + posCard C →
      ∃ C' : (Fin d → Bool) → ℕ, (hypercubeGraph d).PebblingSteps C C' ∧ 2 ≤ C' (zeroVec d)) :
    chungProp d := by
  refine ⟨fun C hC ↦ SimpleGraph.isPebblingSolvable_iff_forall.mpr fun r ↦ ?_, fun C hC r ↦ ?_⟩
  · let e := xorIso r
    have hcnt : 2 ^ d ≤ SimpleGraph.pebblingSize (C ∘ e.symm) := by
      change 2 ^ d ≤ SimpleGraph.pebblingSize (C ∘ e.symm.toEquiv)
      rw [SimpleGraph.pebblingSize_comp_equiv e.symm.toEquiv]; exact hC
    have hsol := h1 (C ∘ e.symm) hcnt
    rw [← xorIso_apply_self r] at hsol
    exact (e.pebblingReachable_iff).mp hsol
  · let e := xorIso r
    have hcnt : 2 * 2 ^ d < SimpleGraph.pebblingSize (C ∘ e.symm) + posCard (C ∘ e.symm) := by
      change 2 * 2 ^ d <
        SimpleGraph.pebblingSize (C ∘ e.symm.toEquiv) + posCard (C ∘ e.symm.toEquiv)
      rw [SimpleGraph.pebblingSize_comp_equiv e.symm.toEquiv,
        posCard_comp_equiv e.symm.toEquiv]; exact hC
    obtain ⟨D', hreachD, hDr⟩ := h2 (C ∘ e.symm) hcnt
    have hr_reach : (hypercubeGraph d).PebblingSteps C (D' ∘ e) := by
      have h' : (hypercubeGraph d).PebblingSteps (C ∘ e.symm) ((D' ∘ e) ∘ e.symm) := by
        convert hreachD using 2; funext x; simp
      exact (e.pebblingSteps_iff).mp h'
    exact ⟨D' ∘ e, hr_reach, by simpa [e, xorIso_apply_self r] using hDr⟩

private lemma hypercube_chung_zero : chungProp 0 := by
  refine chungProp_zero_iff 0 (fun C hC ↦ ?_) (fun C hC ↦ ?_)
  · have heq : SimpleGraph.pebblingSize C = C (zeroVec 0) := by
      rw [SimpleGraph.pebblingSize_def, Fintype.sum_unique]
      exact congrArg C (Subsingleton.elim _ _)
    rw [pow_zero, heq] at hC; exact SimpleGraph.canReachTarget_of_le hC
  · have hpos : posCard C ≤ 1 := by simpa using posCard_le_card C
    have heq : SimpleGraph.pebblingSize C = C (zeroVec 0) := by
      rw [SimpleGraph.pebblingSize_def, Fintype.sum_unique]
      exact congrArg C (Subsingleton.elim _ _)
    rw [pow_zero] at hC
    refine ⟨C, PebblingSteps.refl C, ?_⟩
    by_contra hlt
    have hpos' : posCard C ≤ C (zeroVec 0) := by
      simpa [heq] using posCard_le_pebblingSize C
    omega

private lemma hypercube_chung_one : chungProp 1 := by
  let u : Fin 1 → Bool := fun _ ↦ true
  let r : Fin 1 → Bool := zeroVec 1
  have h0_eq : ∀ z : Fin 0 → Bool, halfEmb0 0 false z = r :=
    fun _ ↦ funext fun i ↦ by fin_cases i; rfl
  have h1_eq : ∀ z : Fin 0 → Bool, halfEmb0 0 true z = u :=
    fun _ ↦ funext fun i ↦ by fin_cases i; rfl
  have hsum : ∀ C : (Fin 1 → Bool) → ℕ, SimpleGraph.pebblingSize C = C r + C u := fun C ↦ by
    rw [SimpleGraph.pebblingSize_def, sum_halfEmb0]
    congr 1 <;> rw [Fintype.sum_unique] <;> simp [h0_eq, h1_eq]
  have hadj : (hypercubeGraph 1).Adj u r := by
    rw [hypercubeGraph_adj]
    exact ⟨0, by simp [u, r, zeroVec], fun j hj ↦ absurd (Subsingleton.elim j 0) hj⟩
  refine chungProp_zero_iff 1 (fun C hC ↦ ?_) (fun C hC ↦ ?_)
  · have := hsum C
    by_cases hr1 : 1 ≤ C r
    · exact SimpleGraph.canReachTarget_of_le hr1
    · exact SimpleGraph.pebblingReachable_iff_exists.mpr ⟨SimpleGraph.pebblingMove C u r,
        PebblingSteps.single (SimpleGraph.pebblingStep_pebblingMove hadj
          (by rw [pow_one] at hC; omega)), by rw [SimpleGraph.pebblingMove_apply_target]; omega⟩
  · have hpos : posCard C = (if 0 < C r then 1 else 0) + (if 0 < C u then 1 else 0) := by
      rw [posCard, Finset.card_filter, sum_halfEmb0]
      congr 1 <;> rw [Fintype.sum_unique] <;> simp [h0_eq, h1_eq]
    rw [pow_one, hsum C, hpos] at hC
    by_cases hr2 : 2 ≤ C r
    · exact ⟨C, PebblingSteps.refl C, hr2⟩
    · by_cases hr1 : C r = 1
      · exact ⟨SimpleGraph.pebblingMove C u r, PebblingSteps.single
          (SimpleGraph.pebblingStep_pebblingMove hadj (by split_ifs at hC <;> omega)),
          by rw [SimpleGraph.pebblingMove_apply_target]; omega⟩
      · have hu4 : 4 ≤ C u := by split_ifs at hC <;> omega
        obtain ⟨D, hreach, _, hDr, _⟩ := PebblingSteps.transfer_mul hadj 2 hu4
        exact ⟨D, hreach, by dsimp only [r] at hDr; rw [hDr]; omega⟩

private lemma hypercube_chung_step1 {d : ℕ} (ih : chungProp d) :
    ∀ C : (Fin (d + 1) → Bool) → ℕ, 2 ^ (d + 1) ≤ SimpleGraph.pebblingSize C →
      (hypercubeGraph (d + 1)).PebblingReachable C (zeroVec (d + 1)) := by
  intro C hC
  let f₀ := halfEmb0 d false; let f₁ := halfEmb0 d true
  have hr₀ : f₀ (zeroVec d) = zeroVec (d + 1) := funext fun i ↦ by cases i using Fin.cases <;> rfl
  have hsum : SimpleGraph.pebblingSize C =
      SimpleGraph.pebblingSize (C ∘ f₀) + SimpleGraph.pebblingSize (C ∘ f₁) := by
    rw [SimpleGraph.pebblingSize_def, SimpleGraph.pebblingSize_def, SimpleGraph.pebblingSize_def,
      sum_halfEmb0]; rfl
  rw [pow_succ', hsum] at hC
  by_cases hp0 : 2 ^ d ≤ SimpleGraph.pebblingSize (C ∘ f₀)
  · obtain ⟨D₀, hreach0, hD0⟩ := SimpleGraph.pebblingReachable_iff_exists.mp
      ((SimpleGraph.isPebblingSolvable_iff_forall.mp (ih.1 (C ∘ f₀) hp0)) (zeroVec d))
    obtain ⟨D, hreach, hDf, _⟩ := pebblingSteps_lift_of_injHom f₀ (halfEmb0_inj d false) C hreach0
    exact SimpleGraph.pebblingReachable_iff_exists.mpr ⟨D, hreach, by rw [← hr₀, hDf]; exact hD0⟩
  · by_cases hp1 : 2 * 2 ^ d < SimpleGraph.pebblingSize (C ∘ f₁) + posCard (C ∘ f₁)
    · obtain ⟨D₁, hreach1, hD1⟩ := ih.2 (C ∘ f₁) hp1 (zeroVec d)
      obtain ⟨D, hreach, hDf, _⟩ := pebblingSteps_lift_of_injHom f₁ (halfEmb0_inj d true) C hreach1
      have hDf1 : 2 ≤ D (f₁ (zeroVec d)) := by rw [hDf]; exact hD1
      have hadj : (hypercubeGraph (d + 1)).Adj (f₁ (zeroVec d)) (zeroVec (d + 1)) := by
        rw [← hr₀]; exact halfEmb0_adj d (zeroVec d)
      exact SimpleGraph.pebblingReachable_iff_exists.mpr
        ⟨SimpleGraph.pebblingMove D (f₁ (zeroVec d)) (zeroVec (d + 1)),
          hreach.trans (PebblingSteps.single (SimpleGraph.pebblingStep_pebblingMove hadj hDf1)),
          by rw [SimpleGraph.pebblingMove_apply_target]; omega⟩
    · have hpush_le : 2 ^ d ≤ SimpleGraph.pebblingSize (C ∘ f₀) + pairSum (C ∘ f₁) := by
        have he1 := evenPosCard_le_posCard (C ∘ f₁)
        have hpe := pebblingSize_add_evenPosCard (C ∘ f₁); omega
      obtain ⟨D, hreachD, hDp0, _⟩ := fullMatchingPush (halfEmb0_inj d false)
        (halfEmb0_inj d true) (halfEmb0_disj d) (halfEmb0_adj d) C
      have hD_le : 2 ^ d ≤ SimpleGraph.pebblingSize (D ∘ f₀) := by
        change 2 ^ d ≤ SimpleGraph.pebblingSize (D ∘ halfEmb0 d false); rw [hDp0]; exact hpush_le
      obtain ⟨D₀, hreach0, hD0⟩ := SimpleGraph.pebblingReachable_iff_exists.mp
        ((SimpleGraph.isPebblingSolvable_iff_forall.mp (ih.1 (D ∘ f₀) hD_le)) (zeroVec d))
      obtain ⟨D', hreach', hD'f, _⟩ :=
        pebblingSteps_lift_of_injHom f₀ (halfEmb0_inj d false) D hreach0
      exact SimpleGraph.pebblingReachable_iff_exists.mpr
        ⟨D', hreachD.trans hreach', by rw [← hr₀, hD'f]; exact hD0⟩

private lemma hypercube_half0_or_quad {m : ℕ} (ih_m : chungProp m) (ih_s : chungProp (m + 1))
    (C : (Fin (m + 2) → Bool) → ℕ) :
    let h0 := halfEmb0 (m + 1) false; let h1 := halfEmb0 (m + 1) true
    let f1 := quadEmb m true false; let f3 := quadEmb m true true
    ((2 * 2 ^ (m + 1) < SimpleGraph.pebblingSize (C ∘ h0) + posCard (C ∘ h0)) ∨
    (2 ^ (m + 1) ≤ SimpleGraph.pebblingSize (C ∘ h0) ∧
      2 * 2 ^ (m + 1) < SimpleGraph.pebblingSize (C ∘ h1) + posCard (C ∘ h1)) ∨
    (2 * 2 ^ (m + 1) < SimpleGraph.pebblingSize (C ∘ h0) + pairSum (C ∘ h1) +
      posCard (C ∘ h0)) ∨
    (2 ^ (m + 1) - SimpleGraph.pebblingSize (C ∘ h0) ≤ pairSum (C ∘ h1) ∧
      2 * 2 ^ (m + 1) < (SimpleGraph.pebblingSize (C ∘ h1) - 2 * (2 ^ (m + 1) -
        SimpleGraph.pebblingSize (C ∘ h0))) + (posCard (C ∘ h1) - (2 ^ (m + 1) -
        SimpleGraph.pebblingSize (C ∘ h0) - (pairSum (C ∘ h1) - evenPosCard (C ∘ h1))))) ∨
    ((2 * 2 ^ m + 1 - SimpleGraph.pebblingSize (C ∘ f1) - posCard (C ∘ f1)) +
      (2 ^ (m + 1) - SimpleGraph.pebblingSize (C ∘ h0)) ≤ pairSum (C ∘ f3))) →
    ∃ C' : (Fin (m + 2) → Bool) → ℕ,
      (hypercubeGraph (m + 2)).PebblingSteps C C' ∧ 2 ≤ C' (zeroVec (m + 2)) := by
  intro h0 h1 f1 f3 hcond
  have hh0_z : h0 (zeroVec (m + 1)) = zeroVec (m + 2) :=
    funext fun i ↦ by cases i using Fin.cases <;> rfl
  have hadj_h : (hypercubeGraph (m + 2)).Adj (h1 (zeroVec (m + 1))) (zeroVec (m + 2)) := by
    rw [← hh0_z]; exact halfEmb0_adj (m + 1) (zeroVec (m + 1))
  rcases hcond with hc1 | ⟨hc2a, hc2b⟩ | hc3 | ⟨hc4a, hc4b⟩ | hc5
  · obtain ⟨D₀, hreach0, hD0⟩ := ih_s.2 (C ∘ h0) hc1 (zeroVec (m + 1))
    obtain ⟨D, hreach, hDf, _⟩ :=
      pebblingSteps_lift_of_injHom h0 (halfEmb0_inj (m + 1) false) C hreach0
    exact ⟨D, hreach, by rw [← hh0_z, hDf]; exact hD0⟩
  · exact disjoint_pair_two_pebble h1 h0 (halfEmb0_inj (m + 1) true) (halfEmb0_inj (m + 1) false)
      (halfEmb0_disj (m + 1)) hadj_h hh0_z (ih_s.2 (C ∘ h1) hc2b (zeroVec (m + 1)))
      ((SimpleGraph.isPebblingSolvable_iff_forall.mp (ih_s.1 (C ∘ h0) hc2a)) (zeroVec (m + 1)))
  · obtain ⟨D, hreachD, hDp, hDq⟩ := fullMatchingPush (halfEmb0_inj (m + 1) false)
      (halfEmb0_inj (m + 1) true) (halfEmb0_disj (m + 1)) (halfEmb0_adj (m + 1)) C
    have hD_lt : 2 * 2 ^ (m + 1) < SimpleGraph.pebblingSize (D ∘ h0) + posCard (D ∘ h0) := by
      change 2 * 2 ^ (m + 1) < SimpleGraph.pebblingSize (D ∘ halfEmb0 (m + 1) false) +
        posCard (D ∘ halfEmb0 (m + 1) false)
      rw [hDp]; exact lt_of_lt_of_le hc3 (Nat.add_le_add_left hDq _)
    obtain ⟨D₀, hreach0, hD0⟩ := ih_s.2 (D ∘ h0) hD_lt (zeroVec (m + 1))
    obtain ⟨D', hreach', hD'f, _⟩ :=
      pebblingSteps_lift_of_injHom h0 (halfEmb0_inj (m + 1) false) D hreach0
    exact ⟨D', hreachD.trans hreach', by rw [← hh0_z, hD'f]; exact hD0⟩
  · obtain ⟨D, hreachD, hDp0, hDp1, hDq1⟩ := optimalMatchingPush (halfEmb0_inj (m + 1) false)
      (halfEmb0_inj (m + 1) true) (halfEmb0_disj (m + 1)) (halfEmb0_adj (m + 1)) C hc4a
    have hD0_ge : 2 ^ (m + 1) ≤ SimpleGraph.pebblingSize (D ∘ h0) := by
      change 2 ^ (m + 1) ≤ SimpleGraph.pebblingSize (D ∘ halfEmb0 (m + 1) false)
      rw [hDp0]; exact le_add_tsub
    have hD1_lt : 2 * 2 ^ (m + 1) < SimpleGraph.pebblingSize (D ∘ h1) + posCard (D ∘ h1) := by
      change 2 * 2 ^ (m + 1) < SimpleGraph.pebblingSize (D ∘ halfEmb0 (m + 1) true) +
        posCard (D ∘ halfEmb0 (m + 1) true)
      rw [hDp1]; exact lt_of_lt_of_le hc4b (Nat.add_le_add_left hDq1 _)
    obtain ⟨D', hreach', hD'⟩ := disjoint_pair_two_pebble h1 h0 (halfEmb0_inj (m + 1) true)
      (halfEmb0_inj (m + 1) false) (halfEmb0_disj (m + 1)) hadj_h hh0_z
      (ih_s.2 (D ∘ h1) hD1_lt (zeroVec (m + 1)))
      ((SimpleGraph.isPebblingSolvable_iff_forall.mp (ih_s.1 (D ∘ h0) hD0_ge)) (zeroVec (m + 1)))
    exact ⟨D', hreachD.trans hreach', hD'⟩
  · let f0 := quadEmb m false false; let f2 := quadEmb m false true
    let ka : ℕ := 2 * 2 ^ m + 1 - SimpleGraph.pebblingSize (C ∘ f1) - posCard (C ∘ f1)
    let kb : ℕ := 2 ^ (m + 1) - SimpleGraph.pebblingSize (C ∘ h0)
    have hS_eq : pairSum (C ∘ f3) = SimpleGraph.pebblingSize (fun x ↦ C (f3 x) / 2) := by
      rw [pairSum, SimpleGraph.pebblingSize_def]; rfl
    obtain ⟨ga, hga_le, hga_cnt⟩ := SimpleGraph.exists_le_pebblingSize_eq
      (D := fun x ↦ C (f3 x) / 2) (t := ka)
      (by rw [← hS_eq]; exact le_trans (Nat.le_add_right ka kb) hc5)
    let rem : (Fin m → Bool) → ℕ := fun x ↦ C (f3 x) / 2 - ga x
    have hrem_cnt : kb ≤ SimpleGraph.pebblingSize rem := by
      have hrem_sum : SimpleGraph.pebblingSize rem + SimpleGraph.pebblingSize ga =
          pairSum (C ∘ f3) := by
        rw [SimpleGraph.pebblingSize_def, SimpleGraph.pebblingSize_def, ← Finset.sum_add_distrib,
          pairSum]
        exact Finset.sum_congr rfl fun x _ ↦ Nat.sub_add_cancel (hga_le x)
      rw [hga_cnt] at hrem_sum; linarith only [hrem_sum, hc5]
    obtain ⟨gb, hgb_le, hgb_cnt⟩ := SimpleGraph.exists_le_pebblingSize_eq hrem_cnt
    obtain ⟨D₁, hreach1, h1f3, h1f1, h1out⟩ := matchingPush_subset (quadEmb_inj m true false)
      (quadEmb_inj m true true) (quadEmb_disj (by decide)) (quadEmb_adj_1 true) Finset.univ ga C
      (fun x _ ↦ by have h := hga_le x; dsimp only [f3] at h; omega)
    have h1f3' : ∀ x, D₁ (f3 x) = C (f3 x) - 2 * ga x := fun x ↦ h1f3 x (Finset.mem_univ x)
    obtain ⟨D₂, hreach2, _, h2f2, h2out⟩ := matchingPush_subset (quadEmb_inj m false true)
      (quadEmb_inj m true true) (quadEmb_disj (by decide)) (quadEmb_adj_0 true) Finset.univ gb D₁
      fun x _ ↦ by
        rw [h1f3' x]; have := hga_le x; have h2 := hgb_le x; dsimp only [rem] at h2; omega
    have hD2_f1 : ∀ x, D₂ (f1 x) = C (f1 x) + ga x := fun x ↦ by
      dsimp only [f1]
      rw [h2out _ fun u _ ↦ ⟨quadEmb_disj (by decide) x u, quadEmb_disj (by decide) x u⟩]
      exact h1f1 x (Finset.mem_univ x)
    have hf1_gt : 2 * 2 ^ m < SimpleGraph.pebblingSize (D₂ ∘ f1) + posCard (D₂ ∘ f1) := by
      have hp : SimpleGraph.pebblingSize (D₂ ∘ f1) = SimpleGraph.pebblingSize (C ∘ f1) + ka := by
        simp only [SimpleGraph.pebblingSize_def, Function.comp_apply, hD2_f1,
          Finset.sum_add_distrib]
        rw [← SimpleGraph.pebblingSize_def ga, hga_cnt]
      have hq : posCard (C ∘ f1) ≤ posCard (D₂ ∘ f1) :=
        posCard_mono fun x ↦ by dsimp [Function.comp]; rw [hD2_f1 x]; exact Nat.le_add_right _ _
      have hsub : ∀ a b c : ℕ, a ≤ b + c + (a - b - c) := fun _ _ _ ↦ by omega
      linarith only [hsub (2 * 2 ^ m + 1) (SimpleGraph.pebblingSize (C ∘ f1)) (posCard (C ∘ f1)),
        hp, hq]
    have hD2_f0 : ∀ x, D₂ (f0 x) = C (f0 x) := fun x ↦ by
      dsimp only [f0, f1, f3]
      rw [h2out _ fun u _ ↦ ⟨quadEmb_disj (by decide) x u, quadEmb_disj (by decide) x u⟩,
        h1out _ fun u _ ↦ ⟨quadEmb_disj (by decide) x u, quadEmb_disj (by decide) x u⟩]
    have hD2_f2 : ∀ x, D₂ (f2 x) = C (f2 x) + gb x := fun x ↦ by
      dsimp only [f1, f2, f3]
      rw [h2f2 x (Finset.mem_univ x),
        h1out _ fun u _ ↦ ⟨quadEmb_disj (by decide) x u, quadEmb_disj (by decide) x u⟩]
    have hh0_ge : 2 ^ (m + 1) ≤ SimpleGraph.pebblingSize (D₂ ∘ h0) := by
      have hsplit_h0 : ∀ g : (Fin (m + 2) → Bool) → ℕ, SimpleGraph.pebblingSize (g ∘ h0) =
          SimpleGraph.pebblingSize (g ∘ f0) + SimpleGraph.pebblingSize (g ∘ f2) := fun g ↦ by
        simp only [SimpleGraph.pebblingSize_def, Function.comp_apply]; exact sum_quad_half0 false g
      rw [hsplit_h0 D₂]
      have hp0 : SimpleGraph.pebblingSize (D₂ ∘ f0) = SimpleGraph.pebblingSize (C ∘ f0) := by
        simp only [SimpleGraph.pebblingSize_def, Function.comp_apply, hD2_f0]
      have hp2 : SimpleGraph.pebblingSize (D₂ ∘ f2) = SimpleGraph.pebblingSize (C ∘ f2) + kb := by
        simp only [SimpleGraph.pebblingSize_def, Function.comp_apply, hD2_f2,
          Finset.sum_add_distrib]
        rw [← SimpleGraph.pebblingSize_def gb, hgb_cnt]
      have hadd : 2 ^ (m + 1) ≤ SimpleGraph.pebblingSize (C ∘ h0) + kb := le_add_tsub
      linarith only [hp0, hp2, hsplit_h0 C, hadd]
    have h1_z' : f1 (zeroVec m) = h1 (zeroVec (m + 1)) := funext fun i ↦ by
      cases i using Fin.cases with | zero => rfl | succ k => cases k using Fin.cases <;> rfl
    have hadj_f1r : (hypercubeGraph (m + 2)).Adj (f1 (zeroVec m)) (zeroVec (m + 2)) := by
      rw [h1_z']; exact hadj_h
    obtain ⟨D₃, hreach3, hD3r⟩ := disjoint_pair_two_pebble f1 h0 (quadEmb_inj m true false)
      (halfEmb0_inj (m + 1) false)
      (fun u y h ↦ halfEmb0_disj (m + 1) (halfEmb0 m false u) y h) hadj_f1r hh0_z
      (ih_m.2 (D₂ ∘ f1) hf1_gt (zeroVec m))
      ((SimpleGraph.isPebblingSolvable_iff_forall.mp (ih_s.1 (D₂ ∘ h0) hh0_ge)) (zeroVec (m + 1)))
    exact ⟨D₃, hreach1.trans (hreach2.trans hreach3), hD3r⟩

private lemma hypercube_step2_quad_facts {m : ℕ} (C : (Fin (m + 2) → Bool) → ℕ) :
    let h0 := halfEmb0 (m + 1) false; let h1 := halfEmb0 (m + 1) true
    let f0 := quadEmb m false false; let f1 := quadEmb m true false
    let f2 := quadEmb m false true; let f3 := quadEmb m true true
    SimpleGraph.pebblingSize (C ∘ h0) =
      SimpleGraph.pebblingSize (C ∘ f0) + SimpleGraph.pebblingSize (C ∘ f2) ∧
    posCard (C ∘ h0) = posCard (C ∘ f0) + posCard (C ∘ f2) ∧
    SimpleGraph.pebblingSize (C ∘ h1) =
      SimpleGraph.pebblingSize (C ∘ f1) + SimpleGraph.pebblingSize (C ∘ f3) ∧
    posCard (C ∘ h1) = posCard (C ∘ f1) + posCard (C ∘ f3) ∧
    pairSum (C ∘ h1) = pairSum (C ∘ f1) + pairSum (C ∘ f3) ∧
    evenPosCard (C ∘ h1) = evenPosCard (C ∘ f1) + evenPosCard (C ∘ f3) ∧
    SimpleGraph.pebblingSize C = SimpleGraph.pebblingSize (C ∘ f0) +
      SimpleGraph.pebblingSize (C ∘ f1) + SimpleGraph.pebblingSize (C ∘ f2) +
      SimpleGraph.pebblingSize (C ∘ f3) ∧
    posCard C = posCard (C ∘ f0) + posCard (C ∘ f1) +
      posCard (C ∘ f2) + posCard (C ∘ f3) := by
  intro h0 h1 f0 f1 f2 f3
  have hs0 : SimpleGraph.pebblingSize (C ∘ h0) =
      SimpleGraph.pebblingSize (C ∘ f0) + SimpleGraph.pebblingSize (C ∘ f2) :=
    by simp only [SimpleGraph.pebblingSize_def, Function.comp_apply]; exact sum_quad_half0 false C
  have hs1 : SimpleGraph.pebblingSize (C ∘ h1) =
      SimpleGraph.pebblingSize (C ∘ f1) + SimpleGraph.pebblingSize (C ∘ f3) :=
    by simp only [SimpleGraph.pebblingSize_def, Function.comp_apply]; exact sum_quad_half0 true C
  have hq0 : posCard (C ∘ h0) = posCard (C ∘ f0) + posCard (C ∘ f2) := by
    simp only [posCard, Finset.card_filter, Function.comp_apply]
    exact sum_quad_half0 false fun w ↦ if 0 < C w then 1 else 0
  have hq1 : posCard (C ∘ h1) = posCard (C ∘ f1) + posCard (C ∘ f3) := by
    simp only [posCard, Finset.card_filter, Function.comp_apply]
    exact sum_quad_half0 true fun w ↦ if 0 < C w then 1 else 0
  refine ⟨hs0, hq0, hs1, hq1, ?_, ?_, ?_, ?_⟩
  · simp only [pairSum, Function.comp_apply]; exact sum_quad_half0 true fun w ↦ C w / 2
  · simp only [evenPosCard, Finset.card_filter, Function.comp_apply]
    exact sum_quad_half0 true fun w ↦ if 0 < C w ∧ C w % 2 = 0 then 1 else 0
  · rw [SimpleGraph.pebblingSize_def, sum_halfEmb0]
    change SimpleGraph.pebblingSize (C ∘ h0) + SimpleGraph.pebblingSize (C ∘ h1) = _
    rw [hs0, hs1]; ring
  · rw [posCard, Finset.card_filter, sum_halfEmb0]
    simp only [posCard, Finset.card_filter, Function.comp_apply] at hq0 hq1 ⊢
    rw [hq0, hq1]; ring

private lemma hypercube_chung_step2 {m : ℕ} (ih_m : chungProp m) (ih_s : chungProp (m + 1)) :
    ∀ C : (Fin (m + 2) → Bool) → ℕ, 2 * 2 ^ (m + 2) < SimpleGraph.pebblingSize C + posCard C →
      ∃ C' : (Fin (m + 2) → Bool) → ℕ,
        (hypercubeGraph (m + 2)).PebblingSteps C C' ∧ 2 ≤ C' (zeroVec (m + 2)) := by
  intro C hbig
  have hf := hypercube_step2_quad_facts C
  have hfs := hypercube_step2_quad_facts (C ∘ swap01 m)
  have hsp : ∀ a b, SimpleGraph.pebblingSize ((C ∘ swap01 m) ∘ quadEmb m a b) =
      SimpleGraph.pebblingSize (C ∘ quadEmb m b a) := fun a b ↦ by
    simp only [SimpleGraph.pebblingSize_def, Function.comp_apply, swap01_quadEmb]
  have hsq : ∀ a b, posCard ((C ∘ swap01 m) ∘ quadEmb m a b) = posCard (C ∘ quadEmb m b a) :=
    fun a b ↦ by simp only [posCard, Finset.card_filter, Function.comp_apply, swap01_quadEmb]
  have hsS : ∀ a b, pairSum ((C ∘ swap01 m) ∘ quadEmb m a b) = pairSum (C ∘ quadEmb m b a) :=
    fun a b ↦ by simp only [pairSum, Function.comp_apply, swap01_quadEmb]
  have hse : ∀ a b, evenPosCard ((C ∘ swap01 m) ∘ quadEmb m a b) =
      evenPosCard (C ∘ quadEmb m b a) := fun a b ↦ by
    simp only [evenPosCard, Finset.card_filter, Function.comp_apply, swap01_quadEmb]
  have hp_eq : ∀ b₀ b₁ : Bool, SimpleGraph.pebblingSize (C ∘ quadEmb m b₀ b₁) =
      2 * pairSum (C ∘ quadEmb m b₀ b₁) + posCard (C ∘ quadEmb m b₀ b₁) -
        evenPosCard (C ∘ quadEmb m b₀ b₁) := fun b₀ b₁ ↦ by
    have := pebblingSize_add_evenPosCard (C ∘ quadEmb m b₀ b₁); omega
  have hM : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  have hpow2 : 2 * 2 ^ (m + 2) = 8 * 2 ^ m := by ring
  have hpow1 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  have hq_le (a b : Bool) : posCard (C ∘ quadEmb m a b) ≤ 2 ^ m := by
    simpa [hM] using posCard_le_card (C ∘ quadEmb m a b)
  have hsplit := quad_case_split (2 ^ m)
    (posCard (C ∘ quadEmb m false false)) (posCard (C ∘ quadEmb m true false))
    (posCard (C ∘ quadEmb m false true)) (posCard (C ∘ quadEmb m true true))
    (evenPosCard (C ∘ quadEmb m false false)) (evenPosCard (C ∘ quadEmb m true false))
    (evenPosCard (C ∘ quadEmb m false true)) (evenPosCard (C ∘ quadEmb m true true))
    (pairSum (C ∘ quadEmb m false false)) (pairSum (C ∘ quadEmb m true false))
    (pairSum (C ∘ quadEmb m false true)) (pairSum (C ∘ quadEmb m true true))
    (hq_le false false) (hq_le true false) (hq_le false true) (hq_le true true)
    (evenPosCard_le_posCard _) (evenPosCard_le_posCard _)
    (evenPosCard_le_posCard _) (evenPosCard_le_posCard _)
    (evenPosCard_le_pairSum _) (evenPosCard_le_pairSum _)
    (evenPosCard_le_pairSum _) (evenPosCard_le_pairSum _) (by
      rw [← hp_eq false false, ← hp_eq true false, ← hp_eq false true, ← hp_eq true true]
      linarith [hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2, hbig, hpow2])
  rw [← hp_eq false false, ← hp_eq true false, ← hp_eq false true, ← hp_eq true true] at hsplit
  have hpull : (∃ D', (hypercubeGraph (m + 2)).PebblingSteps (C ∘ swap01 m) D' ∧
      2 ≤ D' (zeroVec (m + 2))) →
      ∃ C', (hypercubeGraph (m + 2)).PebblingSteps C C' ∧ 2 ≤ C' (zeroVec (m + 2)) := by
    rintro ⟨D', hreachD, hDr⟩
    have hreach' : (hypercubeGraph (m + 2)).PebblingSteps (C ∘ (swap01 m).symm)
        ((D' ∘ swap01 m) ∘ (swap01 m).symm) := by
      have hc : C ∘ (swap01 m).symm = C ∘ swap01 m := rfl
      have hd : (D' ∘ swap01 m) ∘ (swap01 m).symm = D' := by funext x; simp
      rw [hc, hd]; exact hreachD
    exact ⟨D' ∘ swap01 m, ((swap01 m).pebblingSteps_iff).mp hreach',
      by simpa [swap01_zeroVec] using hDr⟩
  rcases hsplit with c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8 | c9 | c10
  · exact hypercube_half0_or_quad ih_m ih_s C (Or.inl (by rw [hf.1, hf.2.1, hpow1]; linarith))
  · exact hypercube_half0_or_quad ih_m ih_s C (Or.inr (Or.inl (by
      rw [hf.1, hf.2.2.1, hf.2.2.2.1, hpow1]; exact ⟨by linarith, by linarith⟩)))
  · exact hypercube_half0_or_quad ih_m ih_s C (Or.inr (Or.inr (Or.inl (by
      rw [hf.1, hf.2.1, hf.2.2.2.2.1, hpow1]; linarith))))
  · exact hypercube_half0_or_quad ih_m ih_s C (Or.inr (Or.inr (Or.inr (Or.inl (by
      rw [hf.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hpow1]
      exact ⟨c4.1, by linarith⟩)))))
  · exact hpull (hypercube_half0_or_quad ih_m ih_s (C ∘ swap01 m) (Or.inl (by
      rw [hfs.1, hfs.2.1, hsp false false, hsp false true, hsq false false, hsq false true, hpow1]
      linarith)))
  · exact hpull (hypercube_half0_or_quad ih_m ih_s (C ∘ swap01 m) (Or.inr (Or.inl (by
      rw [hfs.1, hfs.2.2.1, hfs.2.2.2.1, hsp false false, hsp true false, hsp false true,
        hsp true true, hsq true false, hsq true true, hpow1]; exact ⟨by linarith, by linarith⟩))))
  · exact hpull (hypercube_half0_or_quad ih_m ih_s (C ∘ swap01 m) (Or.inr (Or.inr (Or.inl (by
      rw [hfs.1, hfs.2.1, hfs.2.2.2.2.1, hsp false false, hsp false true, hsq false false,
        hsq false true, hsS true false, hsS true true, hpow1]; linarith)))))
  · exact hpull (hypercube_half0_or_quad ih_m ih_s (C ∘ swap01 m)
      (Or.inr (Or.inr (Or.inr (Or.inl (by
      rw [hfs.1, hfs.2.2.1, hfs.2.2.2.1, hfs.2.2.2.2.1, hfs.2.2.2.2.2.1, hsp false false,
        hsp true false, hsp false true, hsp true true, hsq true false, hsq true true,
        hsS true false, hsS true true, hse true false, hse true true, hpow1]
      exact ⟨c8.1, by linarith⟩))))))
  · exact hypercube_half0_or_quad ih_m ih_s C (Or.inr (Or.inr (Or.inr (Or.inr (by
      rw [hf.1, hpow1, ← Nat.sub_sub]; exact c9)))))
  · exact hpull (hypercube_half0_or_quad ih_m ih_s (C ∘ swap01 m)
      (Or.inr (Or.inr (Or.inr (Or.inr (by
      rw [hfs.1, hsp false false, hsp true false, hsp false true, hsq true false, hsS true true,
        hpow1, ← Nat.sub_sub]; exact c10))))))

private lemma hypercube_chung (d : ℕ) : chungProp d := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    rcases d with _ | _ | m
    · exact hypercube_chung_zero
    · exact hypercube_chung_one
    · have ih_m := ih m (by omega); have ih_s := ih (m + 1) (by omega)
      refine chungProp_zero_iff (m + 2) (hypercube_chung_step1 ih_s)
        (hypercube_chung_step2 ih_m ih_s)

/-- Exact pebbling number of the `d`-dimensional hypercube `Q_d`: `π(Q_d) = 2 ^ d`. -/
theorem hypercube_pebbling_number (d : ℕ) :
    (hypercubeGraph d).pebblingNumber = ((2 ^ d : ℕ) : ℕ∞) := by
  refine le_antisymm ?_ ?_
  · rw [SimpleGraph.pebblingNumber_le_coe_iff, SimpleGraph.isPebblingUniversal_iff_forall]
    exact fun C hC ↦ (hypercube_chung d).1 C hC.ge
  · let r : Fin d → Bool := fun _ ↦ false
    let u : Fin d → Bool := fun _ ↦ true
    have hreach : (hypercubeGraph d).Reachable u r :=
      (SimpleGraph.connected_hypercubeGraph d).preconnected u r
    have hdist : (hypercubeGraph d).dist u r = d := by
      rw [SimpleGraph.dist_hypercubeGraph]; simp [hammingDist, r, u]
    have hle := (SimpleGraph.hypercubeGraph d).two_pow_dist_le_rootPebblingNumber hreach
    rw [hdist] at hle
    exact hle.trans ((hypercubeGraph d).rootPebblingNumber_le_pebblingNumber r)

end HypercubePebbling

end Papers.arxiv_2509_11024
