module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Jaehn, Niklas Jost, "Approximation
   guarantees for Hub Covering Problems", arXiv:2503.02566, https://arxiv.org/abs/2503.02566.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_02566/README.md.
-/

public import Papers.arxiv_2503_02566.Defs

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Encoded Computational Model for Hub Covering Variant 1 (MA 1 and SA 1)

Defines `HCP1Instance`, its framed Turing-machine encoding `encHCP1`, pseudometric / metric
well-formedness predicates (`IsPseudoMetric`, `IsMetric`, `WellFormed`), exact rational tour
threshold verification (`tourValidBool`, `tourValidBool_eq_true_iff_real`), polynomial-time
feasibility checkers (`isFeasibleMA1List`, `isFeasibleSA1List`), and the `MinOptProblem` interfaces
`minMA1`, `minUnweightedMA1`, `minCapMA1`, `minSA1`, `minCapSA1` (`main.tex:198–288, 343–349`).
-/

public section

namespace Papers.arxiv_2503_02566

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-- Encoded instance of Hub Covering Problem Variant 1 (SA 1 / MA 1) on a metric graph with
nonnegative integer distances `dist` on `B ⊔ H` (indices `0..|B|-1` for branches and
`|B|..|B|+|H|-1` for hubs), rational discount `α = alphaNum / alphaDen ∈ [0, 1]`, and rational
threshold `φ = phiNum / phiDen ≥ 0` (`main.tex:198–288`). -/
@[ext]
structure HCP1Instance where
  /-- Number of branches `|B|` (encoded in unary). -/
  numBranches : ℕ
  /-- Setup costs of potential hubs `H = Fin hubCosts.length`. -/
  hubCosts : List ℕ
  /-- Delivery tasks `(b, b') ∈ τ`. -/
  tasks : List (ℕ × ℕ)
  /-- Full distance matrix on `|B| + |H|` vertices (branch `b` at index `b`, hub `h` at
  `|B| + h`). -/
  dist : List (List ℕ)
  /-- Numerator of the hub-to-hub discount factor `α = alphaNum / alphaDen`. -/
  alphaNum : ℕ
  /-- Positive denominator of `α`. -/
  alphaDen : ℕ
  /-- Numerator of the tour-length threshold `φ = phiNum / phiDen`. -/
  phiNum : ℕ
  /-- Positive denominator of `φ`. -/
  phiDen : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed Turing-machine encoding of `HCP1Instance`. -/
enc_structure encHCP1 : HCP1Instance where
  numBranches : encUnary,
  hubCosts : (encList encNat),
  tasks : (encList (encPair encNat encNat)),
  dist : (encList (encList encNat)),
  alphaNum : encNat,
  alphaDen : encNat,
  phiNum : encNat,
  phiDen : encNat

namespace HCP1Instance

/-- Distance lookup `d(u, v)` in `I.dist` (defaulting to `0` out of bounds). -/
@[expose] def distAt (I : HCP1Instance) (u v : ℕ) : ℕ :=
  (I.dist.getD u []).getD v 0

/-- In-bounds evaluation of `distAt`. -/
theorem distAt_of_lt (I : HCP1Instance) {u v : ℕ} (hu : u < I.dist.length)
    (hv : v < I.dist[u].length) : I.distAt u v = I.dist[u][v] := by
  simp only [distAt]
  rw [List.getD_eq_getElem I.dist [] hu, List.getD_eq_getElem I.dist[u] 0 hv]

/-- Branch-to-hub distance `d(b, h)`. -/
@[expose] def bhDist (I : HCP1Instance) (b h : ℕ) : ℕ :=
  I.distAt b (I.numBranches + h)

/-- Hub-to-hub distance `d(h, h')`. -/
@[expose] def hhDist (I : HCP1Instance) (h h' : ℕ) : ℕ :=
  I.distAt (I.numBranches + h) (I.numBranches + h')

/-- Hub-to-branch distance `d(h', b')`. -/
@[expose] def hbDist (I : HCP1Instance) (h' b' : ℕ) : ℕ :=
  I.distAt (I.numBranches + h') b'

/-- Exact integer cross-multiplied test for
`d(b, h) + (alphaNum / alphaDen) · d(h, h') + d(h', b') ≤ phiNum / phiDen`. -/
@[expose] def tourValidBool (I : HCP1Instance) (b h h' b' : ℕ) : Bool :=
  decide (I.phiDen * (I.alphaDen * I.bhDist b h + I.alphaNum * I.hhDist h h' +
    I.alphaDen * I.hbDist h' b') ≤ I.phiNum * I.alphaDen)

/-- Integer cross-multiplied characterization of `HCP1Instance.tourValidBool`. -/
theorem tourValidBool_eq_true_iff (I : HCP1Instance) (b h h' b' : ℕ) :
    I.tourValidBool b h h' b' = true ↔
      I.phiDen * (I.alphaDen * I.bhDist b h + I.alphaNum * I.hhDist h h' +
        I.alphaDen * I.hbDist h' b') ≤ I.phiNum * I.alphaDen :=
  decide_eq_true_iff

/-- Equivalence between `tourValidBool` and the exact real-number Variant 1 inequality. -/
theorem tourValidBool_eq_true_iff_real (I : HCP1Instance) (hα : 0 < I.alphaDen)
    (hφ : 0 < I.phiDen) (b h h' b' : ℕ) :
    I.tourValidBool b h h' b' = true ↔
      (I.bhDist b h : ℝ) + ((I.alphaNum : ℝ) / I.alphaDen) * I.hhDist h h' +
        (I.hbDist h' b' : ℝ) ≤ (I.phiNum : ℝ) / I.phiDen := by
  have hαr : (0 : ℝ) < I.alphaDen := by exact_mod_cast hα
  have hφr : (0 : ℝ) < I.phiDen := by exact_mod_cast hφ
  have hid : ((I.bhDist b h : ℝ) + ((I.alphaNum : ℝ) / I.alphaDen) * I.hhDist h h' +
      (I.hbDist h' b' : ℝ)) * I.phiDen * I.alphaDen =
      (I.phiDen : ℝ) * ((I.alphaDen : ℝ) * I.bhDist b h +
        (I.alphaNum : ℝ) * I.hhDist h h' + (I.alphaDen : ℝ) * I.hbDist h' b') := by
    field_simp [hαr.ne']
  simp only [tourValidBool, decide_eq_true_eq]
  constructor
  · intro hle
    have hreal : (I.phiDen : ℝ) * ((I.alphaDen : ℝ) * I.bhDist b h +
        (I.alphaNum : ℝ) * I.hhDist h h' + (I.alphaDen : ℝ) * I.hbDist h' b') ≤
        (I.phiNum : ℝ) * I.alphaDen := by exact_mod_cast hle
    rw [le_div_iff₀ hφr]
    exact le_of_mul_le_mul_right (by linarith) hαr
  · intro hle
    have hmul := mul_le_mul_of_nonneg_right ((le_div_iff₀ hφr).1 hle) hαr.le
    rw [hid] at hmul
    exact_mod_cast hmul

/-- Genuine pseudometric property on the `|B| + |H|` vertices of `I.dist`. -/
@[expose] def IsPseudoMetric (I : HCP1Instance) : Prop :=
  let N := I.numBranches + I.hubCosts.length
  I.dist.length = N ∧
  (∀ r ∈ I.dist, r.length = N) ∧
  (∀ u < N, I.distAt u u = 0) ∧
  (∀ u < N, ∀ v < N, I.distAt u v = I.distAt v u) ∧
  (∀ u < N, ∀ v < N, ∀ w < N, I.distAt u w ≤ I.distAt u v + I.distAt v w)

/-- Strict metric property (`d(u, v) = 0 ↔ u = v` in addition to `IsPseudoMetric`). -/
@[expose] def IsMetric (I : HCP1Instance) : Prop :=
  I.IsPseudoMetric ∧
    ∀ u < I.numBranches + I.hubCosts.length, ∀ v < I.numBranches + I.hubCosts.length,
      I.distAt u v = 0 → u = v

/-- Well-formedness of an `HCP1Instance`: valid rational parameters `α ∈ [0, 1]`, `φ ≥ 0`,
pseudometric distances, and tasks in range. -/
@[expose] def WellFormed (I : HCP1Instance) : Prop :=
  0 < I.alphaDen ∧ I.alphaNum ≤ I.alphaDen ∧ 0 < I.phiDen ∧
  I.IsPseudoMetric ∧
  ∀ p ∈ I.tasks, p.1 < I.numBranches ∧ p.2 < I.numBranches

/-- Standing assumption of Section 2 (`main.tex:232`): every branch appears in at least one task. -/
@[expose] def EveryBranchInTask (I : HCP1Instance) : Prop :=
  ∀ b < I.numBranches, ∃ b', (b, b') ∈ I.tasks ∨ (b', b) ∈ I.tasks

/-- Combinatorial MA 1 feasibility for open hub set `C`. -/
@[expose] def IsMA1Cover (I : HCP1Instance) (C : Finset (Fin I.hubCosts.length)) : Prop :=
  ∀ p ∈ I.tasks, ∃ h ∈ C, ∃ h' ∈ C, I.tourValidBool p.1 h.1 h'.1 p.2 = true

/-- Combinatorial SA 1 feasibility for open hub set `C` and branch assignment `a`. -/
@[expose] def IsSA1Solution (I : HCP1Instance) (C : Finset (Fin I.hubCosts.length))
    (a : Fin I.numBranches → Fin I.hubCosts.length) : Prop :=
  (∀ b, a b ∈ C) ∧
    ∀ p ∈ I.tasks, ∀ (h1 : p.1 < I.numBranches) (h2 : p.2 < I.numBranches),
      I.tourValidBool p.1 (a ⟨p.1, h1⟩).1 (a ⟨p.2, h2⟩).1 p.2 = true

/-- `I` admits a feasible MA 1 solution. -/
@[expose] def MA1Feasible (I : HCP1Instance) : Prop :=
  ∃ C : Finset (Fin I.hubCosts.length), I.IsMA1Cover C

/-- `I` admits a feasible capacitated MA 1 solution with at most `p` hubs. -/
@[expose] def CapMA1Feasible (I : HCP1Instance) (p : ℕ) : Prop :=
  ∃ C : Finset (Fin I.hubCosts.length), I.IsMA1Cover C ∧ C.card ≤ p

/-- `I` admits a feasible SA 1 solution. -/
@[expose] def SA1Feasible (I : HCP1Instance) : Prop :=
  ∃ (C : Finset (Fin I.hubCosts.length)) (a : Fin I.numBranches → Fin I.hubCosts.length),
    I.IsSA1Solution C a

/-- `I` admits a feasible capacitated SA 1 solution with at most `p` hubs. -/
@[expose] def CapSA1Feasible (I : HCP1Instance) (p : ℕ) : Prop :=
  ∃ (C : Finset (Fin I.hubCosts.length)) (a : Fin I.numBranches → Fin I.hubCosts.length),
    I.IsSA1Solution C a ∧ C.card ≤ p

/-- Executable MA 1 feasibility verifier for an open-hub list `Y`. -/
@[expose] def isFeasibleMA1List (I : HCP1Instance) (Y : List ℕ) : Bool :=
  Y.all (fun h => decide (h < I.hubCosts.length)) &&
    I.tasks.all fun p => Y.any fun h => Y.any fun h' => I.tourValidBool p.1 h h' p.2

/-- Executable SA 1 feasibility verifier for `(openHubs, assign)`. -/
@[expose] def isFeasibleSA1List (I : HCP1Instance) (sol : List ℕ × List ℕ) : Bool :=
  sol.1.all (fun h => decide (h < I.hubCosts.length)) &&
    decide (sol.2.length = I.numBranches) &&
    ((List.range I.numBranches).all fun b => decide (sol.2.getD b 0 ∈ sol.1)) &&
    (I.tasks.all fun p => I.tourValidBool p.1 (sol.2.getD p.1 0) (sol.2.getD p.2 0) p.2)

/-- Specification of `isFeasibleMA1List`. -/
theorem isFeasibleMA1List_eq_true_iff (I : HCP1Instance) (Y : List ℕ) :
    I.isFeasibleMA1List Y = true ↔
      (∀ h ∈ Y, h < I.hubCosts.length) ∧
        ∀ p ∈ I.tasks, ∃ h ∈ Y, ∃ h' ∈ Y, I.tourValidBool p.1 h h' p.2 = true := by
  simp only [isFeasibleMA1List, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq]

/-- Specification of `isFeasibleSA1List`. -/
theorem isFeasibleSA1List_eq_true_iff (I : HCP1Instance) (sol : List ℕ × List ℕ) :
    I.isFeasibleSA1List sol = true ↔
      (∀ h ∈ sol.1, h < I.hubCosts.length) ∧
      sol.2.length = I.numBranches ∧
      (∀ b < I.numBranches, sol.2.getD b 0 ∈ sol.1) ∧
      (∀ p ∈ I.tasks, I.tourValidBool p.1 (sol.2.getD p.1 0) (sol.2.getD p.2 0) p.2 = true) := by
  simp only [isFeasibleSA1List, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.mem_range, and_assoc]

/-- `distAt` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_distAt {γ : Type} {enc : γ ↪ List Bool}
    {inst : γ → HCP1Instance} {u v : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encHCP1)
    (hu : ComputableInPolyTime u enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => (inst x).distAt (u x) (v x)) enc encNat := by
  unfold distAt
  exact listGetD_binary (encA := encNat) 0
    (listGetD_binary (encA := encList encNat) [] (encHCP1_dist_polyTime hi) hu) hv

/-- `tourValidBool` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_tourValidBool {γ : Type} {enc : γ ↪ List Bool}
    {inst : γ → HCP1Instance} {b h h' b' : γ → ℕ}
    (hi : ComputableInPolyTime inst enc encHCP1)
    (hb : ComputableInPolyTime b enc encNat)
    (hh : ComputableInPolyTime h enc encNat)
    (hh' : ComputableInPolyTime h' enc encNat)
    (hb' : ComputableInPolyTime b' enc encNat) :
    ComputableInPolyTime (fun x => (inst x).tourValidBool (b x) (h x) (h' x) (b' x))
      enc encBool := by
  unfold tourValidBool bhDist hhDist hbDist
  have hnb : ComputableInPolyTime (fun x => (inst x).numBranches) enc encNat :=
    ComputableInPolyTime.unary_to_binary.comp (encHCP1_numBranches_polyTime hi)
  have hd1 := computableInPolyTime_distAt hi hb (binary_add' hnb hh)
  have hd2 := computableInPolyTime_distAt hi (binary_add' hnb hh) (binary_add' hnb hh')
  have hd3 := computableInPolyTime_distAt hi (binary_add' hnb hh') hb'
  have hαd := encHCP1_alphaDen_polyTime hi
  have hαn := encHCP1_alphaNum_polyTime hi
  have hφd := encHCP1_phiDen_polyTime hi
  have hφn := encHCP1_phiNum_polyTime hi
  exact binary_le'
    (binary_mul' hφd (binary_add' (binary_add' (binary_mul' hαd hd1) (binary_mul' hαn hd2))
      (binary_mul' hαd hd3)))
    (binary_mul' hφn hαd)

/-- `isFeasibleMA1List` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isFeasibleMA1List :
    ComputableInPolyTime (fun p : HCP1Instance × List ℕ => p.1.isFeasibleMA1List p.2)
      (encPair encHCP1 (encList encNat)) encBool := by
  unfold isFeasibleMA1List
  have h1 : ComputableInPolyTime
      (fun p : HCP1Instance × List ℕ => p.2.all fun h => decide (h < p.1.hubCosts.length))
      (encPair encHCP1 (encList encNat)) encBool := by
    refine ComputableInPolyTime.allWithInput (snd _ _) ?_
    exact binary_lt' (snd _ _)
      (ComputableInPolyTime.unary_to_binary.comp
        ((length_list encNat).comp (encHCP1_hubCosts_polyTime ((fst _ _).comp (fst _ _)))))
  have h2 : ComputableInPolyTime
      (fun p : HCP1Instance × List ℕ =>
        p.1.tasks.all fun t => p.2.any fun h => p.2.any fun h' => p.1.tourValidBool t.1 h h' t.2)
      (encPair encHCP1 (encList encNat)) encBool := by
    refine ComputableInPolyTime.allWithInput (encHCP1_tasks_polyTime (fst _ _)) ?_
    refine ComputableInPolyTime.anyWithInput ((snd _ _).comp (fst _ _)) ?_
    refine ComputableInPolyTime.anyWithInput ((snd _ _).comp ((fst _ _).comp (fst _ _))) ?_
    exact computableInPolyTime_tourValidBool
      ((fst _ _).comp ((fst _ _).comp ((fst _ _).comp (fst _ _))))
      ((fst _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
      ((snd _ _).comp (fst _ _))
      (snd _ _)
      ((snd _ _).comp ((snd _ _).comp ((fst _ _).comp (fst _ _))))
  exact ComputableInPolyTime.bool_and' h1 h2

/-- `isFeasibleSA1List` is computable in polynomial time. -/
@[fun_prop] theorem computableInPolyTime_isFeasibleSA1List :
    ComputableInPolyTime (fun p : HCP1Instance × (List ℕ × List ℕ) => p.1.isFeasibleSA1List p.2)
      (encPair encHCP1 encSASolution) encBool := by
  unfold isFeasibleSA1List
  have h1 : ComputableInPolyTime
      (fun p : HCP1Instance × (List ℕ × List ℕ) =>
        p.2.1.all fun h => decide (h < p.1.hubCosts.length))
      (encPair encHCP1 encSASolution) encBool := by
    refine ComputableInPolyTime.allWithInput ((fst _ _).comp (snd _ _)) ?_
    exact binary_lt' (snd _ _)
      (ComputableInPolyTime.unary_to_binary.comp
        ((length_list encNat).comp (encHCP1_hubCosts_polyTime ((fst _ _).comp (fst _ _)))))
  have h2 : ComputableInPolyTime
      (fun p : HCP1Instance × (List ℕ × List ℕ) => decide (p.2.2.length = p.1.numBranches))
      (encPair encHCP1 encSASolution) encBool :=
    decide_eq' ((length_list encNat).comp ((snd _ _).comp (snd _ _)))
      (encHCP1_numBranches_polyTime (fst _ _))
  have h3 : ComputableInPolyTime
      (fun p : HCP1Instance × (List ℕ × List ℕ) =>
        (List.range p.1.numBranches).all fun b => decide (p.2.2.getD b 0 ∈ p.2.1))
      (encPair encHCP1 encSASolution) encBool := by
    have hrange : ComputableInPolyTime
        (fun p : HCP1Instance × (List ℕ × List ℕ) => List.range p.1.numBranches)
        (encPair encHCP1 encSASolution) (encList encUnary) :=
      ComputableInPolyTime.range.comp (encHCP1_numBranches_polyTime (fst _ _))
    refine ComputableInPolyTime.allWithInput hrange ?_
    have hget : ComputableInPolyTime
        (fun q : (HCP1Instance × (List ℕ × List ℕ)) × ℕ => q.1.2.2.getD q.2 0)
        (encPair (encPair encHCP1 encSASolution) encUnary) encNat :=
      (ComputableInPolyTime.listGetD 0).comp
        (((snd _ _).comp ((snd _ _).comp (fst _ _))).prod (snd _ _))
    exact decide_mem ((fst _ _).comp ((snd _ _).comp (fst _ _))) hget
  have h4 : ComputableInPolyTime
      (fun p : HCP1Instance × (List ℕ × List ℕ) =>
        p.1.tasks.all fun t => p.1.tourValidBool t.1 (p.2.2.getD t.1 0) (p.2.2.getD t.2 0) t.2)
      (encPair encHCP1 encSASolution) encBool := by
    refine ComputableInPolyTime.allWithInput (encHCP1_tasks_polyTime (fst _ _)) ?_
    have hg1 : ComputableInPolyTime
        (fun q : (HCP1Instance × (List ℕ × List ℕ)) × (ℕ × ℕ) => q.1.2.2.getD q.2.1 0)
        (encPair (encPair encHCP1 encSASolution) (encPair encNat encNat)) encNat :=
      listGetD_binary 0 ((snd _ _).comp ((snd _ _).comp (fst _ _))) ((fst _ _).comp (snd _ _))
    have hg2 : ComputableInPolyTime
        (fun q : (HCP1Instance × (List ℕ × List ℕ)) × (ℕ × ℕ) => q.1.2.2.getD q.2.2 0)
        (encPair (encPair encHCP1 encSASolution) (encPair encNat encNat)) encNat :=
      listGetD_binary 0 ((snd _ _).comp ((snd _ _).comp (fst _ _))) ((snd _ _).comp (snd _ _))
    exact computableInPolyTime_tourValidBool
      ((fst _ _).comp (fst _ _)) ((fst _ _).comp (snd _ _)) hg1 hg2 ((snd _ _).comp (snd _ _))
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3) h4

/-- Optimal MA 1 cost (or `0` if infeasible). -/
noncomputable def optMA1 (I : HCP1Instance) : ℕ :=
  by
  classical
  exact if h : I.MA1Feasible then
    Nat.find (⟨hubSetCost I.hubCosts h.choose, h.choose, h.choose_spec, le_rfl⟩ :
      ∃ w : ℕ, ∃ C : Finset (Fin I.hubCosts.length), I.IsMA1Cover C ∧ hubSetCost I.hubCosts C ≤ w)
  else 0

/-- Lower bound for `optMA1`. -/
theorem optMA1_le {I : HCP1Instance} {C : Finset (Fin I.hubCosts.length)} (hC : I.IsMA1Cover C) :
    I.optMA1 ≤ hubSetCost I.hubCosts C := by
  classical
  rw [optMA1, dite_eq_left ⟨C, hC⟩]
  exact Nat.find_min' _ ⟨C, hC, le_rfl⟩

/-- `optMA1` is `0` when infeasible. -/
theorem optMA1_eq_zero_of_not_feasible {I : HCP1Instance} (h : ¬ I.MA1Feasible) :
    I.optMA1 = 0 := by
  classical
  rw [optMA1, dite_eq_right h]

/-- Attainment of `optMA1`. -/
theorem exists_optMA1 {I : HCP1Instance} (hI : I.MA1Feasible) :
    ∃ C : Finset (Fin I.hubCosts.length), I.IsMA1Cover C ∧ hubSetCost I.hubCosts C = I.optMA1 := by
  classical
  rw [optMA1, dite_eq_left hI]
  generalize_proofs h
  obtain ⟨C, hC, hle⟩ := Nat.find_spec h
  exact ⟨C, hC, le_antisymm hle (Nat.find_min' h ⟨C, hC, le_rfl⟩)⟩

/-- Optimal capacitated MA 1 cost (or `0` if infeasible). -/
noncomputable def capOptMA1 (I : HCP1Instance) (p : ℕ) : ℕ :=
  by
  classical
  exact if h : I.CapMA1Feasible p then
    Nat.find (⟨hubSetCost I.hubCosts h.choose, h.choose, h.choose_spec.1, h.choose_spec.2, le_rfl⟩ :
      ∃ w : ℕ, ∃ C : Finset (Fin I.hubCosts.length),
        I.IsMA1Cover C ∧ C.card ≤ p ∧ hubSetCost I.hubCosts C ≤ w)
  else 0

/-- Lower bound for `capOptMA1`. -/
theorem capOptMA1_le {I : HCP1Instance} {p : ℕ} {C : Finset (Fin I.hubCosts.length)}
    (hC : I.IsMA1Cover C) (hcard : C.card ≤ p) :
    I.capOptMA1 p ≤ hubSetCost I.hubCosts C := by
  classical
  rw [capOptMA1, dite_eq_left ⟨C, hC, hcard⟩]
  exact Nat.find_min' _ ⟨C, hC, hcard, le_rfl⟩

/-- `capOptMA1` is `0` when infeasible. -/
theorem capOptMA1_eq_zero_of_not_feasible {I : HCP1Instance} {p : ℕ} (h : ¬ I.CapMA1Feasible p) :
    I.capOptMA1 p = 0 := by
  classical
  rw [capOptMA1, dite_eq_right h]

/-- Attainment of `capOptMA1`. -/
theorem exists_capOptMA1 {I : HCP1Instance} {p : ℕ} (hI : I.CapMA1Feasible p) :
    ∃ C : Finset (Fin I.hubCosts.length),
      I.IsMA1Cover C ∧ C.card ≤ p ∧ hubSetCost I.hubCosts C = I.capOptMA1 p := by
  classical
  rw [capOptMA1, dite_eq_left hI]
  generalize_proofs h
  obtain ⟨C, hC, hcard, hle⟩ := Nat.find_spec h
  exact ⟨C, hC, hcard, le_antisymm hle (Nat.find_min' h ⟨C, hC, hcard, le_rfl⟩)⟩

/-- Optimal SA 1 cost (or `0` if infeasible). -/
noncomputable def optSA1 (I : HCP1Instance) : ℕ :=
  by
  classical
  exact if h : I.SA1Feasible then
    Nat.find (⟨hubSetCost I.hubCosts h.choose, h.choose, h.choose_spec.choose,
      h.choose_spec.choose_spec, le_rfl⟩ :
      ∃ w : ℕ, ∃ (C : Finset (Fin I.hubCosts.length))
        (a : Fin I.numBranches → Fin I.hubCosts.length),
        I.IsSA1Solution C a ∧ hubSetCost I.hubCosts C ≤ w)
  else 0

/-- Lower bound for `optSA1`. -/
theorem optSA1_le {I : HCP1Instance} {C : Finset (Fin I.hubCosts.length)}
    {a : Fin I.numBranches → Fin I.hubCosts.length} (h : I.IsSA1Solution C a) :
    I.optSA1 ≤ hubSetCost I.hubCosts C := by
  classical
  rw [optSA1, dite_eq_left ⟨C, a, h⟩]
  exact Nat.find_min' _ ⟨C, a, h, le_rfl⟩

/-- `optSA1` is `0` when infeasible. -/
theorem optSA1_eq_zero_of_not_feasible {I : HCP1Instance} (h : ¬ I.SA1Feasible) :
    I.optSA1 = 0 := by
  classical
  rw [optSA1, dite_eq_right h]

/-- Attainment of `optSA1`. -/
theorem exists_optSA1 {I : HCP1Instance} (hI : I.SA1Feasible) :
    ∃ (C : Finset (Fin I.hubCosts.length)) (a : Fin I.numBranches → Fin I.hubCosts.length),
      I.IsSA1Solution C a ∧ hubSetCost I.hubCosts C = I.optSA1 := by
  classical
  rw [optSA1, dite_eq_left hI]
  generalize_proofs h
  obtain ⟨C, a, hsol, hle⟩ := Nat.find_spec h
  exact ⟨C, a, hsol, le_antisymm hle (Nat.find_min' h ⟨C, a, hsol, le_rfl⟩)⟩

/-- Optimal capacitated SA 1 cost (or `0` if infeasible). -/
noncomputable def capOptSA1 (I : HCP1Instance) (p : ℕ) : ℕ :=
  by
  classical
  exact if h : I.CapSA1Feasible p then
    Nat.find (⟨hubSetCost I.hubCosts h.choose, h.choose, h.choose_spec.choose,
      h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2, le_rfl⟩ :
      ∃ w : ℕ, ∃ (C : Finset (Fin I.hubCosts.length))
        (a : Fin I.numBranches → Fin I.hubCosts.length),
        I.IsSA1Solution C a ∧ C.card ≤ p ∧ hubSetCost I.hubCosts C ≤ w)
  else 0

/-- Lower bound for `capOptSA1`. -/
theorem capOptSA1_le {I : HCP1Instance} {p : ℕ} {C : Finset (Fin I.hubCosts.length)}
    {a : Fin I.numBranches → Fin I.hubCosts.length} (h : I.IsSA1Solution C a) (hcard : C.card ≤ p) :
    I.capOptSA1 p ≤ hubSetCost I.hubCosts C := by
  classical
  rw [capOptSA1, dite_eq_left ⟨C, a, h, hcard⟩]
  exact Nat.find_min' _ ⟨C, a, h, hcard, le_rfl⟩

/-- `capOptSA1` is `0` when infeasible. -/
theorem capOptSA1_eq_zero_of_not_feasible {I : HCP1Instance} {p : ℕ} (h : ¬ I.CapSA1Feasible p) :
    I.capOptSA1 p = 0 := by
  classical
  rw [capOptSA1, dite_eq_right h]

/-- Attainment of `capOptSA1`. -/
theorem exists_capOptSA1 {I : HCP1Instance} {p : ℕ} (hI : I.CapSA1Feasible p) :
    ∃ (C : Finset (Fin I.hubCosts.length)) (a : Fin I.numBranches → Fin I.hubCosts.length),
      I.IsSA1Solution C a ∧ C.card ≤ p ∧ hubSetCost I.hubCosts C = I.capOptSA1 p := by
  classical
  rw [capOptSA1, dite_eq_left hI]
  generalize_proofs h
  obtain ⟨C, a, hsol, hcard, hle⟩ := Nat.find_spec h
  exact ⟨C, a, hsol, hcard, le_antisymm hle (Nat.find_min' h ⟨C, a, hsol, hcard, le_rfl⟩)⟩

/-- Convert a feasible MA 1 list into a `Finset` cover. -/
theorem isMA1Cover_of_isFeasibleMA1List {I : HCP1Instance} {Y : List ℕ}
    (hY : I.isFeasibleMA1List Y = true) :
    I.IsMA1Cover (Finset.univ.filter fun h : Fin I.hubCosts.length => (h : ℕ) ∈ Y.toFinset) := by
  obtain ⟨hlt, hcov⟩ := (I.isFeasibleMA1List_eq_true_iff Y).1 hY
  intro p hp
  obtain ⟨h, hhY, h', hh'Y, hvt⟩ := hcov p hp
  exact ⟨⟨h, hlt h hhY⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_toFinset.2 hhY⟩,
    ⟨h', hlt h' hh'Y⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_toFinset.2 hh'Y⟩, hvt⟩

/-- Convert a feasible SA 1 pair `(Y, assign)` into a combinatorial SA 1 solution. -/
theorem exists_isSA1Solution_of_isFeasibleSA1List {I : HCP1Instance} {sol : List ℕ × List ℕ}
    (hsol : I.isFeasibleSA1List sol = true) :
    ∃ a : Fin I.numBranches → Fin I.hubCosts.length,
      I.IsSA1Solution
        (Finset.univ.filter fun h : Fin I.hubCosts.length => (h : ℕ) ∈ sol.1.toFinset) a := by
  obtain ⟨hlt, _, hbr, htk⟩ := (I.isFeasibleSA1List_eq_true_iff sol).1 hsol
  refine ⟨fun b => ⟨sol.2.getD b.1 0, hlt _ (hbr b.1 b.isLt)⟩, fun b => ?_, fun p hp h1 h2 => ?_⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, List.mem_toFinset.2 (hbr b.1 b.isLt)⟩
  · exact htk p hp

/-- Convert a combinatorial SA 1 solution into an executable list pair `(Y, assign)`. -/
theorem isFeasibleSA1List_of_isSA1Solution {I : HCP1Instance}
    (hT : ∀ p ∈ I.tasks, p.1 < I.numBranches ∧ p.2 < I.numBranches)
    {C : Finset (Fin I.hubCosts.length)} {a : Fin I.numBranches → Fin I.hubCosts.length}
    (h : I.IsSA1Solution C a) :
    let sol : List ℕ × List ℕ :=
      ((C.image Fin.val).toList, (List.finRange I.numBranches).map fun b => (a b).1)
    I.isFeasibleSA1List sol = true ∧
      sol.1.length = C.card ∧
      hubListCost I.hubCosts sol.1 = hubSetCost I.hubCosts C := by
  intro sol
  have hget : ∀ (b : ℕ) (hb : b < I.numBranches), sol.2.getD b 0 = (a ⟨b, hb⟩).1 := fun b hb => by
    have hlt : b < sol.2.length := by simp [sol, hb]
    rw [List.getD_eq_getElem _ _ hlt]
    simp [sol]
  refine ⟨(I.isFeasibleSA1List_eq_true_iff sol).2 ⟨?_, ?_, ?_, ?_⟩, ?_,
    hubListCost_finset_toList I.hubCosts C⟩
  · intro x hx
    rw [Finset.mem_toList] at hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
    exact j.isLt
  · simp [sol]
  · intro b hb
    rw [hget b hb]
    exact Finset.mem_toList.2 (Finset.mem_image.2 ⟨a ⟨b, hb⟩, h.1 ⟨b, hb⟩, rfl⟩)
  · intro p hp
    obtain ⟨h1, h2⟩ := hT p hp
    rw [hget p.1 h1, hget p.2 h2]
    exact h.2 p hp h1 h2
  · simp [sol, Finset.card_image_of_injective _ Fin.val_injective]

end HCP1Instance

/-- `MinOptProblem` for MA 1. -/
@[expose, simps cost opt] noncomputable def minMA1 : MinOptProblem HCP1Instance (List ℕ) where
  IsValid I := I.WellFormed ∧ I.MA1Feasible
  Feasible I Y := I.isFeasibleMA1List Y = true
  cost I Y := (hubListCost I.hubCosts Y : ℝ)
  opt I := (I.optMA1 : ℝ)
  opt_le I Y _ hY := by
    exact_mod_cast (HCP1Instance.optMA1_le
      (HCP1Instance.isMA1Cover_of_isFeasibleMA1List hY)).trans
      (hubSetCost_filter_le_hubListCost I.hubCosts Y)
  exists_opt I hI := by
    obtain ⟨C, hC, hcost⟩ := HCP1Instance.exists_optMA1 hI.2
    refine ⟨(C.image Fin.val).toList, (I.isFeasibleMA1List_eq_true_iff _).2 ⟨?_, ?_⟩, ?_⟩
    · intro h hh
      rw [Finset.mem_toList] at hh
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hh
      exact j.isLt
    · intro p hp
      obtain ⟨h, hhC, h', hh'C, hvt⟩ := hC p hp
      exact ⟨h.1, Finset.mem_toList.2 (Finset.mem_image.2 ⟨h, hhC, rfl⟩),
        h'.1, Finset.mem_toList.2 (Finset.mem_image.2 ⟨h', hh'C, rfl⟩), hvt⟩
    · exact_mod_cast (hubListCost_finset_toList I.hubCosts C).trans hcost

theorem minMA1_feasible (I : HCP1Instance) (Y : List ℕ) :
    minMA1.Feasible I Y ↔ I.isFeasibleMA1List Y = true := Iff.rfl

/-- `MinOptProblem` for unweighted MA 1 (`c_h = 1` for every hub `h`). -/
@[expose, simps cost opt] noncomputable def minUnweightedMA1 :
    MinOptProblem HCP1Instance (List ℕ) where
  IsValid I := I.WellFormed ∧ IsUnweighted I.hubCosts ∧ I.MA1Feasible
  Feasible I Y := I.isFeasibleMA1List Y = true
  cost I Y := (hubListCost I.hubCosts Y : ℝ)
  opt I := (I.optMA1 : ℝ)
  opt_le I Y hI hY := minMA1.opt_le I Y ⟨hI.1, hI.2.2⟩ hY
  exists_opt I hI := minMA1.exists_opt I ⟨hI.1, hI.2.2⟩

theorem minUnweightedMA1_feasible (I : HCP1Instance) (Y : List ℕ) :
    minUnweightedMA1.Feasible I Y ↔ I.isFeasibleMA1List Y = true := Iff.rfl

/-- `MinOptProblem` for capacitated MA 1. -/
@[expose, simps cost opt] noncomputable def minCapMA1 :
    MinOptProblem (HCP1Instance × ℕ) (List ℕ) where
  IsValid q := q.1.WellFormed ∧ q.1.CapMA1Feasible q.2
  Feasible q Y := q.1.isFeasibleMA1List Y = true ∧ Y.length ≤ q.2
  cost q Y := (hubListCost q.1.hubCosts Y : ℝ)
  opt q := (q.1.capOptMA1 q.2 : ℝ)
  opt_le q Y _ hY := by
    have hcard : (Finset.univ.filter fun h : Fin q.1.hubCosts.length =>
        (h : ℕ) ∈ Y.toFinset).card ≤ q.2 :=
      ((card_filter_mem_le_card Y.toFinset).trans (List.toFinset_card_le Y)).trans hY.2
    exact_mod_cast (HCP1Instance.capOptMA1_le
      (HCP1Instance.isMA1Cover_of_isFeasibleMA1List hY.1) hcard).trans
      (hubSetCost_filter_le_hubListCost q.1.hubCosts Y)
  exists_opt q hq := by
    obtain ⟨C, hC, hcard, hcost⟩ := HCP1Instance.exists_capOptMA1 hq.2
    refine ⟨(C.image Fin.val).toList, ⟨(q.1.isFeasibleMA1List_eq_true_iff _).2 ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · intro h hh
      rw [Finset.mem_toList] at hh
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hh
      exact j.isLt
    · intro p hp
      obtain ⟨h, hhC, h', hh'C, hvt⟩ := hC p hp
      exact ⟨h.1, Finset.mem_toList.2 (Finset.mem_image.2 ⟨h, hhC, rfl⟩),
        h'.1, Finset.mem_toList.2 (Finset.mem_image.2 ⟨h', hh'C, rfl⟩), hvt⟩
    · simpa [Finset.length_toList, Finset.card_image_of_injective _ Fin.val_injective] using hcard
    · exact_mod_cast (hubListCost_finset_toList q.1.hubCosts C).trans hcost

theorem minCapMA1_feasible (q : HCP1Instance × ℕ) (Y : List ℕ) :
    minCapMA1.Feasible q Y ↔ q.1.isFeasibleMA1List Y = true ∧ Y.length ≤ q.2 := Iff.rfl

/-- `MinOptProblem` for SA 1. -/
@[expose, simps cost opt] noncomputable def minSA1 :
    MinOptProblem HCP1Instance (List ℕ × List ℕ) where
  IsValid I := I.WellFormed ∧ I.EveryBranchInTask ∧ I.SA1Feasible
  Feasible I sol := I.isFeasibleSA1List sol = true
  cost I sol := (hubListCost I.hubCosts sol.1 : ℝ)
  opt I := (I.optSA1 : ℝ)
  opt_le I sol _ hsol := by
    obtain ⟨a, ha⟩ := HCP1Instance.exists_isSA1Solution_of_isFeasibleSA1List hsol
    exact_mod_cast (HCP1Instance.optSA1_le ha).trans
      (hubSetCost_filter_le_hubListCost I.hubCosts sol.1)
  exists_opt I hI := by
    obtain ⟨C, a, hsol, hcost⟩ := HCP1Instance.exists_optSA1 hI.2.2
    obtain ⟨hfeas, _, hlist⟩ := HCP1Instance.isFeasibleSA1List_of_isSA1Solution hI.1.2.2.2.2 hsol
    exact ⟨_, hfeas, by exact_mod_cast hlist.trans hcost⟩

theorem minSA1_feasible (I : HCP1Instance) (sol : List ℕ × List ℕ) :
    minSA1.Feasible I sol ↔ I.isFeasibleSA1List sol = true := Iff.rfl

/-- `MinOptProblem` for capacitated SA 1. -/
@[expose, simps cost opt] noncomputable def minCapSA1 :
    MinOptProblem (HCP1Instance × ℕ) (List ℕ × List ℕ) where
  IsValid q := q.1.WellFormed ∧ q.1.EveryBranchInTask ∧ q.1.CapSA1Feasible q.2
  Feasible q sol := q.1.isFeasibleSA1List sol = true ∧ sol.1.length ≤ q.2
  cost q sol := (hubListCost q.1.hubCosts sol.1 : ℝ)
  opt q := (q.1.capOptSA1 q.2 : ℝ)
  opt_le q sol _ hsol := by
    obtain ⟨a, ha⟩ := HCP1Instance.exists_isSA1Solution_of_isFeasibleSA1List hsol.1
    have hcard : (Finset.univ.filter fun h : Fin q.1.hubCosts.length =>
        (h : ℕ) ∈ sol.1.toFinset).card ≤ q.2 :=
      ((card_filter_mem_le_card sol.1.toFinset).trans (List.toFinset_card_le sol.1)).trans hsol.2
    exact_mod_cast (HCP1Instance.capOptSA1_le ha hcard).trans
      (hubSetCost_filter_le_hubListCost q.1.hubCosts sol.1)
  exists_opt q hq := by
    obtain ⟨C, a, hsol, hcard, hcost⟩ := HCP1Instance.exists_capOptSA1 hq.2.2
    obtain ⟨hfeas, hlen, hlist⟩ :=
      HCP1Instance.isFeasibleSA1List_of_isSA1Solution hq.1.2.2.2.2 hsol
    exact ⟨_, ⟨hfeas, hlen.symm ▸ hcard⟩, by exact_mod_cast hlist.trans hcost⟩

theorem minCapSA1_feasible (q : HCP1Instance × ℕ) (sol : List ℕ × List ℕ) :
    minCapSA1.Feasible q sol ↔ q.1.isFeasibleSA1List sol = true ∧ sol.1.length ≤ q.2 := Iff.rfl

end Papers.arxiv_2503_02566
