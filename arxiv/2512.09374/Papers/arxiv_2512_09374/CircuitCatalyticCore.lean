module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind, Srijan Chakraborty, Samir Datta,
   "Derandomizing Isolation In Catalytic Logspace", arXiv:2512.09374,
   https://arxiv.org/abs/2512.09374. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09374.PolyTimeLinSpace
public import CslibFrontier.Computability.Circuit.Boolean.SemiUnbounded.AuxPDACompiler
public import CslibFrontier.Computability.Complexity.Classes.LogCFL
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Semi-Unbounded Circuit Isolation (`lemma:treeweights`) and Layer Double-Counting (`circuit.tex`)

This module formalizes the mathematical core of `circuit.tex` on canonical
`Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit (Fin N)` circuits in alternating
AND-first-layer normal form (`InNormalForm`):

1. **Prefix min-isolation (`IsMinIsolatingUpto`, `IsMinIsolatingLayer`)** and minimum proof-tree
   weights (`minTreeWeight`, `minTreeWeightOpt`).
2. **Block-wise Carter–Wegman weight assignment (`circuitGamma`, `circuitShiftBound`,
   `circuitWeightStep`, `circuitWeight`)** and **`lemma_treeweights`** (`circuit.tex:43-58`):
   starting from a min-isolating weighting on `V_{≤ 2 * k * Δ}`, extending across `Δ` new
   AND-levels with a single random 2-universal hash `h ∈ Γ_{N, r}` leaves at most
   `Δ * N ^ 2 * cwSeedSpace N r / r` bad hashes, together with its binary-encoded density bound
   `filter_range_bad_circuit_le`.
3. **Layer-by-layer inductive double-counting combinatorics**: `circuitLayerCount`,
   `circuitLayerWeightSum`, `circuitAndLayer_iso`, `circuitOrLayer_iso_iff`, and the unique
   layer-tally characterization used by the stack-equipped unambiguous double-counting machine in
   `CircuitDoubleCount.lean`.
-/

public section

namespace Papers.arxiv_2512_09374

open Cslib Cslib.Complexity Cslib.Circuits.Boolean
open Cslib.Circuits.Boolean.LayeredSemiUnboundedCircuit

/-! ### 1. Minimum Proof-Tree Weights and Prefix Min-Isolation -/

section MinTreeWeights

variable {G : Type*}

/-- Minimum proof-tree weight of a gate `g` (or `0` when `¬ C.Eval g`). -/
noncomputable def minTreeWeight (C : LayeredSemiUnboundedCircuit G) (w : G → ℕ) (g : G) : ℕ :=
  sInf (Set.range fun t : ProofTree C g => t.weight w)

/-- Optional minimum proof-tree weight (`some W` iff `C.Eval g` with minimum weight `W`). -/
noncomputable def minTreeWeightOpt (C : LayeredSemiUnboundedCircuit G) (w : G → ℕ) (g : G) :
    Option ℕ :=
  let _ := Classical.propDecidable (C.Eval g)
  if C.Eval g then some (minTreeWeight C w g) else none

theorem minTreeWeight_le (C : LayeredSemiUnboundedCircuit G) (w : G → ℕ) {g : G}
    (t : ProofTree C g) : minTreeWeight C w g ≤ t.weight w :=
  Nat.sInf_le ⟨t, rfl⟩

theorem exists_proofTree_minTreeWeight (C : LayeredSemiUnboundedCircuit G) (w : G → ℕ) {g : G}
    (hg : C.Eval g) : ∃ t : ProofTree C g, t.weight w = minTreeWeight C w g := by
  obtain ⟨t₀⟩ := (C.eval_iff_nonempty_proofTree g).mp hg
  have hne : (Set.range fun t : ProofTree C g => t.weight w).Nonempty := ⟨t₀.weight w, t₀, rfl⟩
  exact Nat.sInf_mem hne

theorem isMinOn_iff_weight_eq_minTreeWeight (C : LayeredSemiUnboundedCircuit G) (w : G → ℕ)
    {g : G} (t : ProofTree C g) :
    IsMinOn (ProofTree.weight w) Set.univ t ↔ t.weight w = minTreeWeight C w g := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hg : C.Eval g := (C.eval_iff_nonempty_proofTree g).mpr ⟨t⟩
    obtain ⟨t₀, ht₀⟩ := exists_proofTree_minTreeWeight C w hg
    exact le_antisymm (ht₀ ▸ hmin t₀) (minTreeWeight_le C w t)
  · intro heq t'
    rw [heq]
    exact minTreeWeight_le C w t'

theorem proofTree_weight_add (C : LayeredSemiUnboundedCircuit G) (w₁ w₂ : G → ℕ) {g : G}
    (t : ProofTree C g) : t.weight (fun x => w₁ x + w₂ x) = t.weight w₁ + t.weight w₂ := by
  induction t with
  | leaf _ => rfl
  | andUnary _ _ ih => simp only [ProofTree.weight, ih]; omega
  | andBinary _ _ _ ihl ihr => simp only [ProofTree.weight, ihl, ihr]; omega
  | orChoice _ _ _ ih => simp only [ProofTree.weight, ih]; omega

theorem proofTree_weight_congr {C : LayeredSemiUnboundedCircuit G} {w₁ w₂ : G → ℕ} {g : G}
    (t : ProofTree C g) (h : ∀ x, C.layer x ≤ C.layer g → w₁ x = w₂ x) :
    t.weight w₁ = t.weight w₂ := by
  induction t with
  | leaf _ => exact h _ le_rfl
  | andUnary hk _ ih =>
    have hlc := C.layer_andUnary hk
    simp only [ProofTree.weight, h _ le_rfl, ih fun x hx => h x (by omega)]
  | andBinary hk _ _ ihl ihr =>
    have hlr := C.layer_andBinary hk
    simp only [ProofTree.weight, h _ le_rfl, ihl fun x hx => h x (by omega),
      ihr fun x hx => h x (by omega)]
  | orChoice hk hch _ ih =>
    have hlc := C.layer_orChild hk hch
    simp only [ProofTree.weight, h _ le_rfl, ih fun x hx => h x (by omega)]

theorem proofTree_weight_eq_sum_andNodes {C : LayeredSemiUnboundedCircuit G} {w : G → ℕ}
    (hsupp : ∀ x, (∀ inp, C.kind x ≠ .and inp) → w x = 0) {g : G} (t : ProofTree C g) :
    t.weight w = (t.andNodes.map w).sum := by
  induction t with
  | leaf hk =>
    have hw : w _ = 0 := hsupp _ fun _ h => by rw [hk] at h; cases h
    simp [ProofTree.weight, ProofTree.andNodes, hw]
  | andUnary _ _ ih =>
    simp [ProofTree.weight, ProofTree.andNodes, ih]
  | andBinary _ _ _ ihl ihr =>
    simp only [ProofTree.weight, ProofTree.andNodes, List.map_cons, List.sum_cons,
      List.map_append, List.sum_append, ihl, ihr]
    omega
  | orChoice hk _ _ ih =>
    have hw : w _ = 0 := hsupp _ fun _ h => by rw [hk] at h; cases h
    simp [ProofTree.weight, ProofTree.andNodes, hw, ih]

theorem proofTree_weight_zero_of_and_ge {C : LayeredSemiUnboundedCircuit G} (hnorm : C.InNormalForm)
    {w : G → ℕ} {m : ℕ} (hsupp : ∀ x, (∀ inp, C.kind x ≠ .and inp) → w x = 0)
    (hge : ∀ x, C.andLevel x < m → w x = 0) {g : G} (hg : C.layer g ≤ 2 * m) (t : ProofTree C g) :
    t.weight w = 0 := by
  rw [proofTree_weight_eq_sum_andNodes hsupp t]
  have hall : ∀ x ∈ t.andNodes, w x = 0 := by
    intro x hx
    -- Every AND-node in `t` has layer strictly below `C.layer g` unless `x = g`, and in all
    -- cases `2 * andLevel x < C.layer g` (for odd layer `2k+1 ≤ 2m`, `k < m`).
    have hlt : 2 * C.andLevel x < C.layer g := by
      clear hge hsupp hg
      induction t with
      | leaf _ => cases hx
      | andUnary hk _ ih =>
        have hlc := C.layer_andUnary hk
        obtain ⟨k, hkL⟩ := hnorm.odd_of_and hk
        simp only [ProofTree.andNodes, List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp only [andLevel, hkL]; omega
        · have := ih hx; omega
      | andBinary hk _ _ ihl ihr =>
        have hlr := C.layer_andBinary hk
        obtain ⟨k, hkL⟩ := hnorm.odd_of_and hk
        simp only [ProofTree.andNodes, List.mem_cons, List.mem_append] at hx
        rcases hx with rfl | hx | hx
        · simp only [andLevel, hkL]; omega
        · have := ihl hx; omega
        · have := ihr hx; omega
      | orChoice hk hch _ ih =>
        have hlc := C.layer_orChild hk hch
        have := ih hx; omega
    exact hge x (by omega)
  have hsum0 : ∀ L : List G, (∀ y ∈ L, w y = 0) → (L.map w).sum = 0 := by
    intro L hL
    induction L with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, hL x List.mem_cons_self, zero_add]
      exact ih fun y hy => hL y (List.mem_cons_of_mem _ hy)
  exact hsum0 t.andNodes hall

/-- `w` is min-isolating at a single layer `l`. -/
@[expose] def IsMinIsolatingAtLayer (C : LayeredSemiUnboundedCircuit G) (w : G → ℕ)
    (l : ℕ) : Prop :=
  ∀ g : G, C.layer g = l → C.Eval g → ∃! t : ProofTree C g, IsMinOn (ProofTree.weight w) Set.univ t

/-- `w` is min-isolating for `V_{≤ l}` (all gates at layers `≤ l`). -/
@[expose] def IsMinIsolatingLe (C : LayeredSemiUnboundedCircuit G) (w : G → ℕ) (l : ℕ) : Prop :=
  ∀ g : G, C.layer g ≤ l → C.Eval g → ∃! t : ProofTree C g, IsMinOn (ProofTree.weight w) Set.univ t

/-- `w` is min-isolating for `V_{≤ 2 * k}` (matching `circuit.tex:46` `V_{\le 2i}`). -/
@[expose] def IsMinIsolatingUpto (C : LayeredSemiUnboundedCircuit G) (w : G → ℕ) (k : ℕ) : Prop :=
  IsMinIsolatingLe C w (2 * k)

theorem isMinIsolatingUpto_zero (C : LayeredSemiUnboundedCircuit G) (hnorm : C.InNormalForm)
    (w : G → ℕ) : IsMinIsolatingUpto C w 0 := by
  intro g hg hev
  have hg0 : C.layer g = 0 := by omega
  obtain ⟨b, hb⟩ := hnorm.leaf_of_layer_zero hg0
  have hbT : b = true := (C.eval_leaf hb).mp hev
  subst hbT
  refine ⟨.leaf hb, isMinOn_univ_iff.mpr fun t => ?_, fun t _ => ?_⟩
  · cases t with
    | leaf _ => exact le_rfl
    | _ => cases hb.symm.trans ‹_›
  · cases t with
    | leaf _ => rfl
    | _ => cases hb.symm.trans ‹_›

theorem isMinIsolating_of_upto (C : LayeredSemiUnboundedCircuit G) (w : G → ℕ) {k : ℕ}
    (hmax : ∀ g : G, C.layer g ≤ 2 * k) (h : IsMinIsolatingUpto C w k) :
    C.IsMinIsolating w :=
  fun g hg => h g (hmax g) hg

theorem isMinIsolatingLe_succ_and {C : LayeredSemiUnboundedCircuit G} (hnorm : C.InNormalForm)
    {w : G → ℕ} {l : ℕ} (heven : Even l) (hprev : IsMinIsolatingLe C w l) :
    IsMinIsolatingLe C w (l + 1) := by
  intro g hgl hev
  rcases Nat.lt_or_eq_of_le hgl with hlt | heq
  · exact hprev g (by omega) hev
  · have hodd : Odd (C.layer g) := by
      rcases heven with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    obtain ⟨inp, hk⟩ := hnorm.and_of_odd hodd
    cases inp with
    | unary c =>
      have hlc : C.layer c = l := by have := C.layer_andUnary hk; omega
      obtain ⟨tc, htcMin, htcUniq⟩ := hprev c hlc.le ((C.eval_andUnary hk).mp hev)
      refine ⟨.andUnary hk tc, (isMinOn_andUnary_iff w hk tc).mpr htcMin, fun t ht => ?_⟩
      cases t with
      | andUnary hk' tc' =>
        cases hk.symm.trans hk'
        rw [htcUniq tc' ((isMinOn_andUnary_iff w hk tc').mp ht)]
      | _ => cases hk.symm.trans ‹_›
    | binary u v =>
      have hlr := C.layer_andBinary hk
      have hlu : C.layer u = l := by omega
      have hlv : C.layer v = l := by omega
      obtain ⟨hu, hv⟩ := (C.eval_andBinary hk).mp hev
      obtain ⟨tu, htuMin, htuUniq⟩ := hprev u hlu.le hu
      obtain ⟨tv, htvMin, htvUniq⟩ := hprev v hlv.le hv
      refine ⟨.andBinary hk tu tv, (isMinOn_andBinary_iff w hk tu tv).mpr ⟨htuMin, htvMin⟩,
        fun t ht => ?_⟩
      cases t with
      | andBinary hk' tu' tv' =>
        cases hk.symm.trans hk'
        obtain ⟨hu', hv'⟩ := (isMinOn_andBinary_iff w hk tu' tv').mp ht
        rw [htuUniq tu' hu', htvUniq tv' hv']
      | _ => cases hk.symm.trans ‹_›

theorem isMinIsolatingLe_succ_or {C : LayeredSemiUnboundedCircuit G} (hnorm : C.InNormalForm)
    {w : G → ℕ} {l : ℕ} (hodd : Odd l) (hprev : IsMinIsolatingLe C w l)
    (hsep : ∀ g : G, C.layer g = l + 1 → C.kind g = .or →
      ∀ u v : G, C.orChild g u → C.orChild g v → u ≠ v → C.Eval u → C.Eval v →
        minTreeWeight C w u ≠ minTreeWeight C w v) :
    IsMinIsolatingLe C w (l + 1) := by
  intro g hgl hev
  rcases Nat.lt_or_eq_of_le hgl with hlt | heq
  · exact hprev g (by omega) hev
  · have hpos : 0 < C.layer g := by omega
    have heven : Even (C.layer g) := by rcases hodd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    have hk : C.kind g = .or := hnorm.or_of_pos_even hpos heven
    obtain ⟨t₀, ht₀⟩ := exists_proofTree_minTreeWeight C w hev
    have ht₀Min : IsMinOn (ProofTree.weight w) Set.univ t₀ :=
      (isMinOn_iff_weight_eq_minTreeWeight C w t₀).mpr ht₀
    refine ⟨t₀, ht₀Min, fun t ht => ?_⟩
    cases t₀ with
    | @orChoice _ u hk₁ hu sub₁ =>
      cases t with
      | @orChoice _ v hk₂ hv sub₂ =>
        have hlu : C.layer u = l := by have := C.layer_orChild hk₁ hu; omega
        have hlv : C.layer v = l := by have := C.layer_orChild hk₂ hv; omega
        have hsub₁ := isMinOn_orChoice_sub w hk₁ hu ht₀Min
        have hsub₂ := isMinOn_orChoice_sub w hk₂ hv ht
        have hevu : C.Eval u := (C.eval_iff_nonempty_proofTree u).mpr ⟨sub₁⟩
        have hevv : C.Eval v := (C.eval_iff_nonempty_proofTree v).mpr ⟨sub₂⟩
        have hwEq : sub₁.weight w = sub₂.weight w := by
          have h1 := (isMinOn_iff_weight_eq_minTreeWeight C w (.orChoice hk₁ hu sub₁)).mp ht₀Min
          have h2 := (isMinOn_iff_weight_eq_minTreeWeight C w (.orChoice hk₂ hv sub₂)).mp ht
          simp only [ProofTree.weight] at h1 h2
          omega
        have huv : u = v := by
          by_contra hne
          have h1 := (isMinOn_iff_weight_eq_minTreeWeight C w sub₁).mp hsub₁
          have h2 := (isMinOn_iff_weight_eq_minTreeWeight C w sub₂).mp hsub₂
          exact hsep g heq hk u v hu hv hne hevu hevv (by omega)
        subst huv
        obtain ⟨_, _, huniq⟩ := hprev u hlu.le hevu
        have hsubEq : sub₂ = sub₁ := (huniq sub₂ hsub₂).trans (huniq sub₁ hsub₁).symm
        subst hsubEq
        rfl
      | _ => cases hk.symm.trans ‹_›
    | _ => cases hk.symm.trans ‹_›

theorem isMinIsolatingLe_or_unique_min_child {C : LayeredSemiUnboundedCircuit G} {w : G → ℕ} {l : ℕ}
    (hiso : IsMinIsolatingLe C w (l + 1)) {g : G} (hgl : C.layer g = l + 1) (hk : C.kind g = .or)
    {u v : G} (hu : C.orChild g u) (hv : C.orChild g v)
    (hevu : C.Eval u) (hevv : C.Eval v)
    (huMin : ∀ c, C.orChild g c → C.Eval c → minTreeWeight C w u ≤ minTreeWeight C w c)
    (hvMin : ∀ c, C.orChild g c → C.Eval c → minTreeWeight C w v ≤ minTreeWeight C w c) :
    u = v := by
  obtain ⟨tu, htu⟩ := exists_proofTree_minTreeWeight C w hevu
  obtain ⟨tv, htv⟩ := exists_proofTree_minTreeWeight C w hevv
  have hevg : C.Eval g := (C.eval_or hk).mpr ⟨u, hu, hevu⟩
  have hminTree : ∀ {c : G} (hc : C.orChild g c) (tc : ProofTree C c),
      tc.weight w = minTreeWeight C w c →
      (∀ c', C.orChild g c' → C.Eval c' → minTreeWeight C w c ≤ minTreeWeight C w c') →
      IsMinOn (ProofTree.weight w) Set.univ (.orChoice hk hc tc) := by
    intro c hc tc htc hcMin
    rw [isMinOn_univ_iff]
    intro t
    cases t with
    | orChoice hk' hc' sub =>
      have hevc' : C.Eval _ := (C.eval_iff_nonempty_proofTree _).mpr ⟨sub⟩
      have h1 := hcMin _ hc' hevc'
      have h2 := minTreeWeight_le C w sub
      simp only [ProofTree.weight, htc]
      omega
    | _ => cases hk.symm.trans ‹_›
  obtain ⟨_, _, huniq⟩ := hiso g hgl.le hevg
  have h1 := huniq (.orChoice hk hu tu) (hminTree hu tu htu huMin)
  have h2 := huniq (.orChoice hk hv tv) (hminTree hv tv htv hvMin)
  have heq := h1.trans h2.symm
  cases heq
  rfl

end MinTreeWeights

/-! ### 2. Circuit Weight Construction & `lemma:treeweights` (`circuit.tex:43-58`) -/

section TreeWeights

/-- Base multiplier `γ = 8 * r + 1` ensuring `2 * circuitShiftBound r γ j < γ ^ j`. -/
@[expose] def circuitGamma (r : ℕ) : ℕ := 8 * r + 1

theorem circuitGamma_eq (r : ℕ) : circuitGamma r = 8 * r + 1 := rfl

/-- Upper bound on the lower-level perturbation `∑_{s=0}^{j-1} 2^(j-s) * r * γ^s` inside a single
block of `Δ` AND-levels. -/
@[expose] def circuitShiftBound (r γ : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => 2 * circuitShiftBound r γ j + 2 * r * γ ^ j

theorem two_mul_circuitShiftBound_lt_pow {r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    2 * circuitShiftBound r (circuitGamma r) j < (circuitGamma r) ^ j := by
  induction j with
  | zero => simp [circuitShiftBound]
  | succ j ih =>
    unfold circuitShiftBound
    have hγ : 4 * r + 2 ≤ circuitGamma r := by unfold circuitGamma; omega
    have hpow : 1 ≤ (circuitGamma r) ^ j := Nat.one_le_pow _ _ (by unfold circuitGamma; omega)
    rw [pow_succ']
    nlinarith

theorem circuitShiftBound_eq_sum (r γ j : ℕ) :
    circuitShiftBound r γ j = ∑ s ∈ Finset.range j, 2 ^ (j - s) * r * γ ^ s := by
  induction j with
  | zero => simp [circuitShiftBound]
  | succ j ih =>
    rw [Finset.sum_range_succ, circuitShiftBound, ih, show j + 1 - j = 1 by omega, pow_one]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hlt : s < j := Finset.mem_range.mp hs
    rw [show j + 1 - s = (j - s) + 1 by omega, pow_succ']
    ring

/-- Boolean indicator whether gate `g` is an AND gate. -/
@[expose] def isAndGate {G : Type*} (C : LayeredSemiUnboundedCircuit G) (g : G) : Bool :=
  match C.kind g with
  | .and _ => true
  | _ => false

theorem isAndGate_eq {G : Type*} (C : LayeredSemiUnboundedCircuit G) (g : G) :
    isAndGate C g = match C.kind g with | .and _ => true | _ => false := rfl

theorem isAndGate_eq_true_iff {G : Type*} (C : LayeredSemiUnboundedCircuit G) (g : G) :
    isAndGate C g = true ↔ ∃ inp, C.kind g = .and inp := by
  unfold isAndGate
  cases h : C.kind g <;> simp

/-- Incremental weight contribution of a single hash seed `hNew` across the first `j` AND-levels
`k * Δ, …, k * Δ + j - 1` of block `k`. -/
@[expose] def circuitWeightStep {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (Δ r k j hNew : ℕ) (g : Fin N) : ℕ :=
  let m := C.andLevel g
  if isAndGate C g && decide (k * Δ ≤ m) && decide (m < k * Δ + j) then
    cwHashBits N r hNew g.val * (circuitGamma r) ^ (m - k * Δ)
  else 0

/-- Full block-wise weight assignment of a sequence `hs` of Carter–Wegman hash seeds:
for an AND gate `g` at AND-level `m = C.andLevel g < hs.length * Δ`,
`circuitWeight C Δ r hs g = cwHashBits N r (hs.getD (m / Δ) 0) g.val * (circuitGamma r) ^ (m % Δ)`,
and `0` on leaves, OR gates, and AND-levels `≥ hs.length * Δ`. -/
@[expose] def circuitWeight {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (Δ r : ℕ) (hs : List ℕ) (g : Fin N) : ℕ :=
  let m := C.andLevel g
  if isAndGate C g && decide (0 < Δ) && decide (m < hs.length * Δ) then
    cwHashBits N r (hs.getD (m / Δ) 0) g.val * (circuitGamma r) ^ (m % Δ)
  else 0

theorem circuitWeight_eq {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (Δ r : ℕ) (hs : List ℕ) (g : Fin N) :
    circuitWeight C Δ r hs g =
      let m := C.andLevel g
      if isAndGate C g && decide (0 < Δ) && decide (m < hs.length * Δ) then
        cwHashBits N r (hs.getD (m / Δ) 0) g.val * (circuitGamma r) ^ (m % Δ)
      else 0 := rfl

theorem circuitWeightStep_zero {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (Δ r k hNew : ℕ) (g : Fin N) :
    circuitWeightStep C Δ r k 0 hNew g = 0 := by
  unfold circuitWeightStep
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h; omega
  · rfl

theorem circuitWeightStep_of_not_and {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (Δ r k j hNew : ℕ) (g : Fin N) (h : ∀ inp, C.kind g ≠ .and inp) :
    circuitWeightStep C Δ r k j hNew g = 0 := by
  unfold circuitWeightStep
  have hf : isAndGate C g = false := by
    cases hEq : isAndGate C g with
    | false => rfl
    | true =>
      obtain ⟨inp, hinp⟩ := (isAndGate_eq_true_iff C g).mp hEq
      exact absurd hinp (h inp)
  simp [hf]

theorem circuitWeight_of_not_and {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (Δ r : ℕ) (hs : List ℕ) (g : Fin N) (h : ∀ inp, C.kind g ≠ .and inp) :
    circuitWeight C Δ r hs g = 0 := by
  unfold circuitWeight
  have hf : isAndGate C g = false := by
    cases hEq : isAndGate C g with
    | false => rfl
    | true =>
      obtain ⟨inp, hinp⟩ := (isAndGate_eq_true_iff C g).mp hEq
      exact absurd hinp (h inp)
  simp [hf]

theorem circuitWeight_append_eq {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    {Δ r : ℕ} (hΔ : 0 < Δ) (hs : List ℕ) (hNew : ℕ) (g : Fin N) :
    circuitWeight C Δ r (hs ++ [hNew]) g =
      circuitWeight C Δ r hs g + circuitWeightStep C Δ r hs.length Δ hNew g := by
  unfold circuitWeight circuitWeightStep
  simp only [hΔ, decide_true, Bool.and_true, List.length_append, List.length_singleton]
  by_cases hand : isAndGate C g = true
  · simp only [hand, Bool.true_and]
    set m := C.andLevel g
    by_cases hlt1 : m < hs.length * Δ
    · have hlt2 : m < (hs.length + 1) * Δ := by
        rw [Nat.add_mul, one_mul]; omega
      have hdiv : m / Δ < hs.length := Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt1)
      have hget : (hs ++ [hNew]).getD (m / Δ) 0 = hs.getD (m / Δ) 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hdiv]
      have hnotge : ¬ hs.length * Δ ≤ m := by omega
      simp only [hlt1, hlt2, hnotge, decide_true, decide_false, Bool.false_and, Bool.false_eq_true,
        ↓reduceIte, add_zero, hget]
    · by_cases hlt2 : m < (hs.length + 1) * Δ
      · have hge : hs.length * Δ ≤ m := by omega
        have hlt3 : m < hs.length * Δ + Δ := by rw [Nat.add_mul, one_mul] at hlt2; exact hlt2
        have hdiv : m / Δ = hs.length := by
          have h1 : hs.length ≤ m / Δ :=
            (Nat.le_div_iff_mul_le hΔ).mpr hge
          have h2 : m / Δ < hs.length + 1 :=
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hlt2)
          omega
        have hmod : m % Δ = m - hs.length * Δ := by
          have hd := Nat.div_add_mod m Δ
          rw [hdiv, mul_comm Δ hs.length] at hd
          omega
        have hget : (hs ++ [hNew]).getD (m / Δ) 0 = hNew := by
          rw [hdiv]
          simp [List.getD_eq_getElem?_getD]
        simp only [hlt1, hlt2, hge, hlt3, decide_true, decide_false, Bool.and_true,
          Bool.false_eq_true, ↓reduceIte, zero_add, hget, hmod]
      · have hnot3 : ¬ m < hs.length * Δ + Δ := by rw [Nat.add_mul, one_mul] at hlt2; exact hlt2
        simp only [hlt1, hlt2, hnot3, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          add_zero]
  · have hf : isAndGate C g = false := Bool.eq_false_iff.mpr hand
    simp [hf]

theorem circuitWeight_le_bound {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    {Δ r : ℕ} (hr : 1 ≤ r) (hs : List ℕ) (g : Fin N) :
    circuitWeight C Δ r hs g ≤ r * (circuitGamma r) ^ Δ := by
  unfold circuitWeight
  dsimp only
  split_ifs with h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hΔ : 0 < Δ := h.1.2
    have hcw : cwHashBits N r (hs.getD (C.andLevel g / Δ) 0) g.val ≤ r :=
      (cwHashBits_lt N hr _ _).le
    have hmod : C.andLevel g % Δ ≤ Δ := (Nat.mod_lt _ hΔ).le
    have hpow : (circuitGamma r) ^ (C.andLevel g % Δ) ≤ (circuitGamma r) ^ Δ :=
      Nat.pow_le_pow_right (by unfold circuitGamma; omega) hmod
    exact Nat.mul_le_mul hcw hpow
  · exact Nat.zero_le _

/-- Perturbation bound on any proof tree rooted at an AND gate `u` at AND-level `k * Δ + j`:
the contribution of `circuitWeightStep C Δ r k j hNew` is at most `circuitShiftBound r γ j`. -/
theorem proofTree_weight_circuitWeightStep_le {N : ℕ} {C : LayeredSemiUnboundedCircuit (Fin N)}
    (hnorm : C.InNormalForm) {Δ r k j hNew : ℕ} (hr : 1 ≤ r) {u : Fin N} {inp : AndInputs (Fin N)}
    (hkind : C.kind u = .and inp) (huL : C.andLevel u = k * Δ + j) (t : ProofTree C u) :
    t.weight (circuitWeightStep C Δ r k j hNew) ≤ circuitShiftBound r (circuitGamma r) j := by
  rw [proofTree_weight_eq_sum_andNodes (circuitWeightStep_of_not_and C Δ r k j hNew) t]
  obtain ⟨rest, hrest, hlt, hprof⟩ := t.andNodes_and_profile hnorm hkind
  rw [hrest, List.map_cons, List.sum_cons]
  have hu0 : circuitWeightStep C Δ r k j hNew u = 0 := by
    unfold circuitWeightStep
    have hnot : ¬ C.andLevel u < k * Δ + j := by omega
    simp [hnot]
  rw [hu0, zero_add]
  have hsum_part : (rest.map (circuitWeightStep C Δ r k j hNew)).sum ≤
      ∑ s ∈ Finset.range j,
        ((rest.filter fun x => decide (C.andLevel x = k * Δ + s)).map
          (circuitWeightStep C Δ r k j hNew)).sum := by
    clear hprof hrest hu0
    induction rest with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have hxs : ∀ y ∈ xs, C.andLevel y < C.andLevel u := fun y hy =>
        hlt y (List.mem_cons_of_mem _ hy)
      have hxlt : C.andLevel x < k * Δ + j := huL ▸ hlt x List.mem_cons_self
      by_cases hxge : k * Δ ≤ C.andLevel x
      · set s₀ := C.andLevel x - k * Δ
        have hs₀ : s₀ ∈ Finset.range j := Finset.mem_range.mpr (by omega)
        have hstep : ∀ s ∈ Finset.range j,
            (((x :: xs).filter fun y => decide (C.andLevel y = k * Δ + s)).map
              (circuitWeightStep C Δ r k j hNew)).sum =
            (if s = s₀ then circuitWeightStep C Δ r k j hNew x else 0) +
            ((xs.filter fun y => decide (C.andLevel y = k * Δ + s)).map
              (circuitWeightStep C Δ r k j hNew)).sum := by
          intro s _
          rw [List.filter_cons]
          by_cases hss : s = s₀
          · subst hss
            have heq : C.andLevel x = k * Δ + s₀ := by omega
            simp [heq]
          · have hne : C.andLevel x ≠ k * Δ + s := by omega
            simp [hne, hss]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq' _ s₀]
        simp only [hs₀, ↓reduceIte]
        exact Nat.add_le_add_left (ih hxs) _
      · have hx0 : circuitWeightStep C Δ r k j hNew x = 0 := by
          unfold circuitWeightStep
          simp [hxge]
        rw [hx0, zero_add]
        refine (ih hxs).trans (Finset.sum_le_sum fun s _ => ?_)
        rw [List.filter_cons]
        split_ifs
        · simp only [List.map_cons, List.sum_cons]; omega
        · exact le_rfl
  rw [circuitShiftBound_eq_sum]
  refine hsum_part.trans (Finset.sum_le_sum fun s hs => ?_)
  have hsj : s < j := Finset.mem_range.mp hs
  have heach : ∀ x ∈ rest.filter (fun y => decide (C.andLevel y = k * Δ + s)),
      circuitWeightStep C Δ r k j hNew x ≤ r * (circuitGamma r) ^ s := by
    intro x hx
    have hxl : C.andLevel x = k * Δ + s := by
      simpa using (List.mem_filter.mp hx).2
    unfold circuitWeightStep
    dsimp only
    split_ifs
    · rw [hxl, Nat.add_sub_cancel_left]
      exact Nat.mul_le_mul_right _ (cwHashBits_lt N hr hNew x.val).le
    · exact Nat.zero_le _
  have hlen : (rest.filter fun y => decide (C.andLevel y = k * Δ + s)).length ≤ 2 ^ (j - s) := by
    have hp := hprof (k * Δ + s) (by omega)
    rw [huL, show k * Δ + j - (k * Δ + s) = j - s by omega] at hp
    exact hp
  have hlist_le : ∀ (L : List (Fin N)) (B : ℕ), (∀ x ∈ L, circuitWeightStep C Δ r k j hNew x ≤ B) →
      (L.map (circuitWeightStep C Δ r k j hNew)).sum ≤ L.length * B := by
    intro L B hB
    induction L with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      have h1 := hB x List.mem_cons_self
      have h2 := ih fun y hy => hB y (List.mem_cons_of_mem _ hy)
      omega
  calc ((rest.filter fun y => decide (C.andLevel y = k * Δ + s)).map
          (circuitWeightStep C Δ r k j hNew)).sum
      ≤ (rest.filter fun y => decide (C.andLevel y = k * Δ + s)).length *
          (r * (circuitGamma r) ^ s) := hlist_le _ _ heach
    _ ≤ 2 ^ (j - s) * (r * (circuitGamma r) ^ s) := Nat.mul_le_mul_right _ hlen
    _ = 2 ^ (j - s) * r * (circuitGamma r) ^ s := by ring

/-- **Lemma `lemma:treeweights` (`circuit.tex:43-58`)**: Given a normal-form layered semi-unbounded
circuit `C` on `Fin N` and a weight sequence `hs` already min-isolating on `V_{≤ 2*hs.length*Δ}`,
extending `hs` by a random Carter–Wegman hash `h ∈ Γ_{N, r}` over the next `Δ` AND-levels yields
at most `Δ * N ^ 2 * cwSeedSpace N r / r` bad hashes. -/
theorem lemma_treeweights {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (hnorm : C.InNormalForm) {Δ r : ℕ} (hΔ : 0 < Δ) (hr : 1 ≤ r)
    (hs : List ℕ) (hPrev : IsMinIsolatingUpto C (circuitWeight C Δ r hs) (hs.length * Δ))
    [DecidablePred fun ab : Fin (cwPrime N r - 1) × Fin (cwPrime N r) =>
      ¬ IsMinIsolatingUpto C
          (circuitWeight C Δ r (hs ++ [ab.1.val * cwPrime N r + ab.2.val]))
          ((hs.length + 1) * Δ)] :
    let p := cwPrime N r
    r * (Finset.univ.filter fun ab : Fin (p - 1) × Fin p =>
      ¬ IsMinIsolatingUpto C (circuitWeight C Δ r (hs ++ [ab.1.val * p + ab.2.val]))
        ((hs.length + 1) * Δ)).card ≤
      Δ * N ^ 2 * cwSeedSpace N r := by
  classical
  intro p
  let k := hs.length
  let w0 : Fin N → ℕ := circuitWeight C Δ r hs
  have hcw_seed : ∀ (ab : Fin (p - 1) × Fin p) (u : ℕ),
      cwHashBits N r (ab.1.val * p + ab.2.val) u = cwHash N r ab.1.val ab.2.val u := by
    intro ab u
    dsimp only [cwHashBits_eq, p]
    have hlt : ab.1.val * cwPrime N r + ab.2.val < (cwPrime N r - 1) * cwPrime N r := by
      have ha : ab.1.val + 1 ≤ cwPrime N r - 1 := ab.1.isLt
      have hb : ab.2.val < cwPrime N r := ab.2.isLt
      nlinarith
    have hp0 : 0 < cwPrime N r := (cwPrime_spec N r).1.pos
    rw [Nat.mod_eq_of_lt hlt, mul_comm ab.1.val (cwPrime N r),
      Nat.mul_add_div hp0, Nat.div_eq_of_lt ab.2.isLt, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt ab.2.isLt]
  let BadT (j : Fin Δ) (u v : Fin N) (ab : Fin (p - 1) × Fin p) : Prop :=
    u ≠ v ∧ (∃ inp, C.kind u = .and inp) ∧ (∃ inp, C.kind v = .and inp) ∧
    C.andLevel u = k * Δ + j.val ∧ C.andLevel v = k * Δ + j.val ∧
    C.Eval u ∧ C.Eval v ∧
    (let wJ := fun x => w0 x + circuitWeightStep C Δ r k j.val (ab.1.val * p + ab.2.val) x
     minTreeWeight C wJ u + cwHash N r ab.1.val ab.2.val u.val * (circuitGamma r) ^ j.val =
     minTreeWeight C wJ v + cwHash N r ab.1.val ab.2.val v.val * (circuitGamma r) ^ j.val)
  -- Step 1: Failing `IsMinIsolatingUpto` at `(k + 1) * Δ` implies some `BadT (j, u, v)` fires.
  have hSub : (Finset.univ.filter fun ab : Fin (p - 1) × Fin p =>
      ¬ IsMinIsolatingUpto C (circuitWeight C Δ r (hs ++ [ab.1.val * p + ab.2.val]))
        ((k + 1) * Δ)) ⊆
      Finset.univ.biUnion fun tup : Fin Δ × Fin N × Fin N =>
        Finset.univ.filter (BadT tup.1 tup.2.1 tup.2.2) := by
    intro ab hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hab ⊢
    set hNew := ab.1.val * p + ab.2.val
    by_contra hnone
    push Not at hnone
    have hIso : ∀ j (hj : j ≤ Δ),
        IsMinIsolatingUpto C (fun x => w0 x + circuitWeightStep C Δ r k j hNew x) (k * Δ + j) := by
      intro j
      induction j with
      | zero =>
        intro _
        have heq : (fun x => w0 x + circuitWeightStep C Δ r k 0 hNew x) = w0 := by
          funext x; simp [circuitWeightStep_zero]
        rw [heq, add_zero]
        exact hPrev
      | succ j ih =>
        intro hj
        have hIsoJ := ih (by omega)
        let wJ := fun x => w0 x + circuitWeightStep C Δ r k j hNew x
        let wJ1 := fun x => w0 x + circuitWeightStep C Δ r k (j + 1) hNew x
        have hAgree : ∀ x, C.layer x ≤ 2 * (k * Δ + j) → wJ1 x = wJ x := by
          intro x hx
          dsimp only [wJ1, wJ, circuitWeightStep]
          by_cases hand : isAndGate C x = true
          · obtain ⟨inp, hinp⟩ := (isAndGate_eq_true_iff C x).mp hand
            obtain ⟨m, hm⟩ := hnorm.odd_of_and hinp
            have hmLt : C.andLevel x < k * Δ + j := by simp only [andLevel, hm]; omega
            have hmLt1 : C.andLevel x < k * Δ + (j + 1) := by omega
            simp [hand, hmLt, hmLt1]
          · have hf : isAndGate C x = false := Bool.eq_false_iff.mpr hand
            simp [hf]
        have hIsoJ_wJ1 : IsMinIsolatingLe C wJ1 (2 * (k * Δ + j)) := by
          intro g hgl hev
          obtain ⟨t, htMin, htUniq⟩ := hIsoJ g hgl hev
          have hwt : ∀ q : ProofTree C g, q.weight wJ1 = q.weight wJ := fun q =>
            proofTree_weight_congr q fun x hx => hAgree x (hx.trans hgl)
          refine ⟨t, isMinOn_univ_iff.mpr fun q => by rw [hwt, hwt]; exact htMin trivial,
            fun q hq => htUniq q (isMinOn_univ_iff.mpr fun r' => by
              rw [← hwt, ← hwt]; exact hq trivial)⟩
        have hIsoOdd : IsMinIsolatingLe C wJ1 (2 * (k * Δ + j) + 1) :=
          isMinIsolatingLe_succ_and hnorm (even_two_mul _) hIsoJ_wJ1
        have hIsoEven : IsMinIsolatingLe C wJ1 (2 * (k * Δ + j) + 2) := by
          refine isMinIsolatingLe_succ_or hnorm ⟨k * Δ + j, rfl⟩ hIsoOdd ?_
          intro g hgl hkg u v hu hv huv hevu hevv
          have hlu : C.layer u = 2 * (k * Δ + j) + 1 := by
            have := C.layer_orChild hkg hu; omega
          have hlv : C.layer v = 2 * (k * Δ + j) + 1 := by
            have := C.layer_orChild hkg hv; omega
          have hAndU : ∃ inp, C.kind u = .and inp := (hnorm.and_of_orChild hkg hu).2
          have hAndV : ∃ inp, C.kind v = .and inp := (hnorm.and_of_orChild hkg hv).2
          have hALu : C.andLevel u = k * Δ + j := by simp only [andLevel, hlu]; omega
          have hALv : C.andLevel v = k * Δ + j := by simp only [andLevel, hlv]; omega
          have hshift : ∀ x : Fin N, C.layer x = 2 * (k * Δ + j) + 1 →
              (∃ inp, C.kind x = .and inp) → C.Eval x →
              minTreeWeight C wJ1 x =
                minTreeWeight C wJ x + cwHash N r ab.1.val ab.2.val x.val *
                  (circuitGamma r) ^ j := by
            intro x hxl hxAnd hxEv
            have hxAL : C.andLevel x = k * Δ + j := by simp only [andLevel, hxl]; omega
            have hxIsAnd : isAndGate C x = true := (isAndGate_eq_true_iff C x).mpr hxAnd
            have hwx : wJ1 x = wJ x + cwHash N r ab.1.val ab.2.val x.val *
                (circuitGamma r) ^ j := by
              dsimp only [wJ1, wJ, circuitWeightStep]
              have h1 : k * Δ ≤ C.andLevel x := by omega
              have h2 : ¬ C.andLevel x < k * Δ + j := by omega
              have h3 : C.andLevel x < k * Δ + (j + 1) := by omega
              have hsub : C.andLevel x - k * Δ = j := by omega
              simp only [hxIsAnd, h1, h2, h3, decide_true, decide_false, Bool.and_true,
                Bool.and_false, ↓reduceIte, Bool.false_eq_true, add_zero, hsub]
              congr 2
              exact hcw_seed ab x.val
            have htree : ∀ t : ProofTree C x,
                t.weight wJ1 = t.weight wJ + cwHash N r ab.1.val ab.2.val x.val *
                  (circuitGamma r) ^ j := by
              intro t
              cases t with
              | @andUnary _ c hk' sub =>
                have hlc : C.layer c ≤ 2 * (k * Δ + j) := by have := C.layer_andUnary hk'; omega
                have hsub := proofTree_weight_congr sub fun z hz => hAgree z (hz.trans hlc)
                simp only [ProofTree.weight, hwx, hsub]; omega
              | @andBinary _ l r' hk' tl tr =>
                have hlr := C.layer_andBinary hk'
                have hll : C.layer l ≤ 2 * (k * Δ + j) := by omega
                have hrl : C.layer r' ≤ 2 * (k * Δ + j) := by omega
                have hsl := proofTree_weight_congr tl fun z hz => hAgree z (hz.trans hll)
                have hsr := proofTree_weight_congr tr fun z hz => hAgree z (hz.trans hrl)
                simp only [ProofTree.weight, hwx, hsl, hsr]; omega
              | leaf hk' =>
                obtain ⟨inp, hinp⟩ := hxAnd; rw [hk'] at hinp; cases hinp
              | orChoice hk' _ _ =>
                obtain ⟨inp, hinp⟩ := hxAnd; rw [hk'] at hinp; cases hinp
            obtain ⟨t1, ht1⟩ := exists_proofTree_minTreeWeight C wJ1 hxEv
            obtain ⟨t0, ht0⟩ := exists_proofTree_minTreeWeight C wJ hxEv
            have hle1 : minTreeWeight C wJ1 x ≤ minTreeWeight C wJ x +
                cwHash N r ab.1.val ab.2.val x.val * (circuitGamma r) ^ j := by
              rw [← ht0, ← htree t0]; exact minTreeWeight_le C wJ1 t0
            have hle2 : minTreeWeight C wJ x +
                cwHash N r ab.1.val ab.2.val x.val * (circuitGamma r) ^ j ≤
                minTreeWeight C wJ1 x := by
              rw [← ht1, htree t1]
              exact Nat.add_le_add_right (minTreeWeight_le C wJ t1) _
            exact le_antisymm hle1 hle2
          intro heqW
          rw [hshift u hlu hAndU hevu, hshift v hlv hAndV hevv] at heqW
          exact hnone (⟨j, by omega⟩, u, v)
            ⟨huv, hAndU, hAndV, hALu, hALv, hevu, hevv, heqW⟩
        simpa only [IsMinIsolatingUpto, show 2 * (k * Δ + (j + 1)) = 2 * (k * Δ + j) + 2 by omega]
          using hIsoEven
    have hFull := hIso Δ le_rfl
    have heq : circuitWeight C Δ r (hs ++ [hNew]) =
        fun x => w0 x + circuitWeightStep C Δ r k Δ hNew x :=
      funext fun x => circuitWeight_append_eq C hΔ hs hNew x
    have hkΔ : k * Δ + Δ = (k + 1) * Δ := by ring
    rw [heq, ← hkΔ] at hab
    exact hab hFull
  -- Step 2: Each single `(j, u, v)` has `r * |BadT j u v| ≤ cwSeedSpace N r`.
  have hEach : ∀ tup : Fin Δ × Fin N × Fin N,
      r * (Finset.univ.filter (BadT tup.1 tup.2.1 tup.2.2)).card ≤ cwSeedSpace N r := by
    rintro ⟨j, u, v⟩
    by_cases hvalid : u ≠ v ∧ (∃ inp, C.kind u = .and inp) ∧ (∃ inp, C.kind v = .and inp) ∧
        C.andLevel u = k * Δ + j.val ∧ C.andLevel v = k * Δ + j.val ∧ C.Eval u ∧ C.Eval v
    · rcases hvalid with ⟨huv, ⟨inpu, hku⟩, ⟨inpv, hkv⟩, hALu, hALv, hevu, hevv⟩
      set B₁ := minTreeWeight C w0 u
      set B₂ := minTreeWeight C w0 v
      set P := circuitShiftBound r (circuitGamma r) j.val
      have hP : 2 * P < (circuitGamma r) ^ j.val := two_mul_circuitShiftBound_lt_pow hr j.val
      obtain ⟨δ, hδ⟩ := exists_unique_shift_of_perturbation (B₁ := B₁) (B₂ := B₂) hP
      have hFilter : Finset.univ.filter (BadT j u v) ⊆
          Finset.univ.filter fun ab : Fin (p - 1) × Fin p =>
            ((cwHash N r ab.1.val ab.2.val u.val : ℕ) : ℤ) =
              δ + ((cwHash N r ab.1.val ab.2.val v.val : ℕ) : ℤ) := by
        intro ab hab
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab ⊢
        set hNew := ab.1.val * p + ab.2.val
        let wJ := fun x => w0 x + circuitWeightStep C Δ r k j.val hNew x
        have hMinBound : ∀ (x : Fin N) (inp : AndInputs (Fin N)),
            C.kind x = .and inp → C.andLevel x = k * Δ + j.val → C.Eval x →
            minTreeWeight C w0 x ≤ minTreeWeight C wJ x ∧
            minTreeWeight C wJ x ≤ minTreeWeight C w0 x + P := by
          intro x inp hkx hxAL hxEv
          constructor
          · obtain ⟨tJ, htJ⟩ := exists_proofTree_minTreeWeight C wJ hxEv
            have hle := minTreeWeight_le C w0 tJ
            rw [← htJ, proofTree_weight_add C w0 _ tJ]; omega
          · obtain ⟨t0, ht0⟩ := exists_proofTree_minTreeWeight C w0 hxEv
            have hle := minTreeWeight_le C wJ t0
            have hsh := proofTree_weight_circuitWeightStep_le (hNew := hNew) hnorm hr hkx hxAL t0
            rw [proofTree_weight_add C w0 _ t0, ht0] at hle
            omega
        have hbu := hMinBound u inpu hku hALu hevu
        have hbv := hMinBound v inpv hkv hALv hevv
        exact hδ (minTreeWeight C wJ u) (minTreeWeight C wJ v)
          (cwHash N r ab.1.val ab.2.val u.val) (cwHash N r ab.1.val ab.2.val v.val)
          hbu.1 hbu.2 hbv.1 hbv.2 hab.2.2.2.2.2.2.2
      exact (Nat.mul_le_mul_left r (Finset.card_le_card hFilter)).trans
        (universal_hashing_lemma hr u.isLt v.isLt (fun h => huv (Fin.ext h)) δ)
    · have hemp : Finset.univ.filter (BadT j u v) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ab _ hbad
        exact hvalid ⟨hbad.1, hbad.2.1, hbad.2.2.1, hbad.2.2.2.1, hbad.2.2.2.2.1,
          hbad.2.2.2.2.2.1, hbad.2.2.2.2.2.2.1⟩
      rw [hemp, Finset.card_empty, mul_zero]; exact Nat.zero_le _
  -- Step 3: Union bound over `Fin Δ × Fin N × Fin N`.
  calc r * (Finset.univ.filter fun ab : Fin (p - 1) × Fin p =>
          ¬ IsMinIsolatingUpto C (circuitWeight C Δ r (hs ++ [ab.1.val * p + ab.2.val]))
            ((k + 1) * Δ)).card
      ≤ r * (Finset.univ.biUnion fun tup : Fin Δ × Fin N × Fin N =>
          Finset.univ.filter (BadT tup.1 tup.2.1 tup.2.2)).card :=
        Nat.mul_le_mul_left r (Finset.card_le_card hSub)
    _ ≤ r * ∑ tup : Fin Δ × Fin N × Fin N,
          (Finset.univ.filter (BadT tup.1 tup.2.1 tup.2.2)).card :=
        Nat.mul_le_mul_left r Finset.card_biUnion_le
    _ = ∑ tup : Fin Δ × Fin N × Fin N,
          r * (Finset.univ.filter (BadT tup.1 tup.2.1 tup.2.2)).card := by
        rw [Finset.mul_sum]
    _ ≤ ∑ _tup : Fin Δ × Fin N × Fin N, cwSeedSpace N r :=
        Finset.sum_le_sum fun tup _ => hEach tup
    _ = Fintype.card (Fin Δ × Fin N × Fin N) * cwSeedSpace N r := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = Δ * N ^ 2 * cwSeedSpace N r := by
        simp only [Fintype.card_prod, Fintype.card_fin]; ring

/-- Binary-encoded seed density bound for `circuitWeight`, matching `hashCompMachine`'s `hdens`
hypothesis (`((List.range (2 ^ b)).filter (!good hs ·)).length ≤ 2 ^ (b - L)`). -/
theorem filter_range_bad_circuit_le {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N))
    (hnorm : C.InNormalForm) {Δ r b L : ℕ} (hΔ : 0 < Δ) (hr : 1 ≤ r) (hbL : L ≤ b)
    (hM_le : cwSeedSpace N r ≤ 2 ^ b) (hrBig : 2 * (Δ * N ^ 2) * 2 ^ L ≤ r)
    (hs : List ℕ) (hPrev : IsMinIsolatingUpto C (circuitWeight C Δ r hs) (hs.length * Δ))
    (good : ℕ → Bool)
    (hgood : ∀ h < 2 ^ b, good h = true ↔
      IsMinIsolatingUpto C (circuitWeight C Δ r (hs ++ [h])) ((hs.length + 1) * Δ)) :
    ((List.range (2 ^ b)).filter fun h => !good h).length ≤ 2 ^ (b - L) := by
  classical
  let p := cwPrime N r
  have hTree := lemma_treeweights C hnorm hΔ hr hs hPrev
  have hcw_eq : ∀ h, cwHashBits N r h = cwHashBits N r (h % cwSeedSpace N r) := fun h => by
    funext u; dsimp only [cwHashBits_eq, cwSeedSpace_eq]; rw [Nat.mod_mod]
  have hwt_mod : ∀ h, circuitWeight C Δ r (hs ++ [h]) =
      circuitWeight C Δ r (hs ++ [h % cwSeedSpace N r]) := fun h => by
    funext g
    rw [circuitWeight_append_eq C hΔ, circuitWeight_append_eq C hΔ]
    congr 1; unfold circuitWeightStep; rw [hcw_eq h]
  refine filter_range_bad_cwHashBits_le (m := N) (r := r) (b := b) (s := L) (K := Δ * N ^ 2)
    hr hbL hM_le hrBig
    (fun ab => ¬ IsMinIsolatingUpto C (circuitWeight C Δ r (hs ++ [ab.1.val * p + ab.2.val]))
      ((hs.length + 1) * Δ))
    hTree good fun seed hseed hfalse => ?_
  have hnot : ¬ IsMinIsolatingUpto C (circuitWeight C Δ r (hs ++ [seed]))
      ((hs.length + 1) * Δ) := by
    intro hok; have := (hgood seed hseed).mpr hok; rw [hfalse] at this; cases this
  have hrec : (seed % cwSeedSpace N r) / p * p + (seed % cwSeedSpace N r) % p =
      seed % cwSeedSpace N r := by rw [mul_comm, Nat.div_add_mod]
  dsimp only; rw [hrec, ← hwt_mod seed]; exact hnot

end TreeWeights

/-! ### 3. Layer-by-Layer Inductive Double-Counting Combinatorics -/

section CircuitDoubleCountMath

variable {N : ℕ} (C : LayeredSemiUnboundedCircuit (Fin N)) (w : Fin N → ℕ)

/-- Number of gates at layer `l` evaluating to `true`. -/
noncomputable def circuitLayerCount (l : ℕ) : ℕ :=
  let _ := Classical.decPred fun g : Fin N => C.layer g = l ∧ C.Eval g
  ((Finset.univ : Finset (Fin N)).filter fun g => C.layer g = l ∧ C.Eval g).card

/-- Sum of minimum proof-tree weights over all true gates at layer `l`. -/
noncomputable def circuitLayerWeightSum (l : ℕ) : ℕ :=
  let _ := Classical.decPred fun g : Fin N => C.layer g = l ∧ C.Eval g
  ∑ g ∈ (Finset.univ : Finset (Fin N)).filter fun g => C.layer g = l ∧ C.Eval g,
    minTreeWeight C w g

/-- Prefix count of true gates among `{0, …, m - 1}` at layer `l`. -/
noncomputable def circuitLayerCountPrefix (l m : ℕ) : ℕ :=
  let _ := Classical.decPred fun g : Fin N => g.val < m ∧ C.layer g = l ∧ C.Eval g
  ((Finset.univ : Finset (Fin N)).filter fun g => g.val < m ∧ C.layer g = l ∧ C.Eval g).card

/-- Prefix sum of minimum proof-tree weights among `{0, …, m - 1}` at layer `l`. -/
noncomputable def circuitLayerWeightSumPrefix (l m : ℕ) : ℕ :=
  let _ := Classical.decPred fun g : Fin N => g.val < m ∧ C.layer g = l ∧ C.Eval g
  ∑ g ∈ (Finset.univ : Finset (Fin N)).filter fun g => g.val < m ∧ C.layer g = l ∧ C.Eval g,
    minTreeWeight C w g

theorem circuitLayerCountPrefix_zero (l : ℕ) : circuitLayerCountPrefix C l 0 = 0 := by
  simp [circuitLayerCountPrefix]

theorem circuitLayerWeightSumPrefix_zero (l : ℕ) : circuitLayerWeightSumPrefix C w l 0 = 0 := by
  simp [circuitLayerWeightSumPrefix]

theorem circuitLayerCountPrefix_all (l : ℕ) :
    circuitLayerCountPrefix C l N = circuitLayerCount C l := by
  unfold circuitLayerCountPrefix circuitLayerCount
  congr 1; ext g; simp

theorem circuitLayerWeightSumPrefix_all (l : ℕ) :
    circuitLayerWeightSumPrefix C w l N = circuitLayerWeightSum C w l := by
  unfold circuitLayerWeightSumPrefix circuitLayerWeightSum
  congr 1; ext g; simp

theorem circuitLayerCountPrefix_succ (l : ℕ) {m : ℕ} (hm : m < N)
    [Decidable (C.layer ⟨m, hm⟩ = l ∧ C.Eval ⟨m, hm⟩)] :
    circuitLayerCountPrefix C l (m + 1) =
      circuitLayerCountPrefix C l m +
        if C.layer ⟨m, hm⟩ = l ∧ C.Eval ⟨m, hm⟩ then 1 else 0 := by
  unfold circuitLayerCountPrefix
  set S := @Finset.filter (Fin N) (fun g => g.val < m ∧ C.layer g = l ∧ C.Eval g)
    (Classical.decPred _) Finset.univ
  set S' := @Finset.filter (Fin N) (fun g => g.val < m + 1 ∧ C.layer g = l ∧ C.Eval g)
    (Classical.decPred _) Finset.univ
  by_cases hmem : C.layer ⟨m, hm⟩ = l ∧ C.Eval ⟨m, hm⟩
  · have hEq : S' = insert ⟨m, hm⟩ S := by
      ext g
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨h1, h2, h3⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | heq
        · exact Or.inr ⟨hlt, h2, h3⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨Nat.lt_succ_self m, hmem.1, hmem.2⟩
        · exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    have hnot : (⟨m, hm⟩ : Fin N) ∉ S := by simp [S]
    change S'.card = S.card + _
    rw [hEq, Finset.card_insert_of_notMem hnot]
    simp only [hmem, and_self, ↓reduceIte]
  · have hEq : S' = S := by
      ext g
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨h1, h2, h3⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | heq
        · exact ⟨hlt, h2, h3⟩
        · have hg : g = ⟨m, hm⟩ := Fin.ext heq
          subst hg; exact absurd ⟨h2, h3⟩ hmem
      · intro ⟨h1, h2, h3⟩; exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    change S'.card = S.card + _
    rw [hEq]; simp only [hmem, ↓reduceIte, add_zero]

theorem circuitLayerWeightSumPrefix_succ (l : ℕ) {m : ℕ} (hm : m < N)
    [Decidable (C.layer ⟨m, hm⟩ = l ∧ C.Eval ⟨m, hm⟩)] :
    circuitLayerWeightSumPrefix C w l (m + 1) =
      circuitLayerWeightSumPrefix C w l m +
        if C.layer ⟨m, hm⟩ = l ∧ C.Eval ⟨m, hm⟩ then minTreeWeight C w ⟨m, hm⟩ else 0 := by
  unfold circuitLayerWeightSumPrefix
  set S := @Finset.filter (Fin N) (fun g => g.val < m ∧ C.layer g = l ∧ C.Eval g)
    (Classical.decPred _) Finset.univ
  set S' := @Finset.filter (Fin N) (fun g => g.val < m + 1 ∧ C.layer g = l ∧ C.Eval g)
    (Classical.decPred _) Finset.univ
  by_cases hmem : C.layer ⟨m, hm⟩ = l ∧ C.Eval ⟨m, hm⟩
  · have hEq : S' = insert ⟨m, hm⟩ S := by
      ext g
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro ⟨h1, h2, h3⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | heq
        · exact Or.inr ⟨hlt, h2, h3⟩
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | ⟨h1, h2, h3⟩)
        · exact ⟨Nat.lt_succ_self m, hmem.1, hmem.2⟩
        · exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    have hnot : (⟨m, hm⟩ : Fin N) ∉ S := by simp [S]
    change (∑ x ∈ S', minTreeWeight C w x) = (∑ x ∈ S, minTreeWeight C w x) + _
    rw [hEq, Finset.sum_insert hnot, add_comm]
    simp only [hmem, and_self, ↓reduceIte]
  · have hEq : S' = S := by
      ext g
      simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨h1, h2, h3⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | heq
        · exact ⟨hlt, h2, h3⟩
        · have hg : g = ⟨m, hm⟩ := Fin.ext heq
          subst hg; exact absurd ⟨h2, h3⟩ hmem
      · intro ⟨h1, h2, h3⟩; exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    change (∑ x ∈ S', minTreeWeight C w x) = (∑ x ∈ S, minTreeWeight C w x) + _
    rw [hEq]; simp only [hmem, ↓reduceIte, add_zero]

/-- **Core layer double-counting uniqueness theorem**: if `sel` assigns to a subset of gates at
layer `l` valid proof trees whose count equals `circuitLayerCount C l` and whose total weight
equals `circuitLayerWeightSum C w l`, then `sel` selects **every** true gate at layer `l`, rejects
every false gate at layer `l`, and assigns a minimum-weight proof tree to each true gate. When `w`
is min-isolating at layer `l`, `sel` is uniquely determined! -/
theorem circuitLayer_doubleCount_spec {l : ℕ} (sel : ∀ g : Fin N, Option (ProofTree C g))
    (hcnt : ((Finset.univ : Finset (Fin N)).filter fun g =>
        C.layer g = l ∧ (sel g).isSome).card = circuitLayerCount C l)
    (hsum : (∑ g ∈ (Finset.univ : Finset (Fin N)).filter fun g =>
        C.layer g = l ∧ (sel g).isSome,
        match sel g with | some t => t.weight w | none => 0) = circuitLayerWeightSum C w l) :
    (∀ g : Fin N, C.layer g = l → ((sel g).isSome ↔ C.Eval g)) ∧
    (∀ (g : Fin N) (t : ProofTree C g), C.layer g = l → sel g = some t →
      IsMinOn (ProofTree.weight w) Set.univ t ∧ t.weight w = minTreeWeight C w g) := by
  let S := (Finset.univ : Finset (Fin N)).filter fun g => C.layer g = l ∧ (sel g).isSome
  let T := @Finset.filter (Fin N) (fun g => C.layer g = l ∧ C.Eval g)
    (Classical.decPred _) Finset.univ
  have hSub : S ⊆ T := by
    intro g hg
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    refine ⟨hg.1, ?_⟩
    cases h : sel g with
    | none => simp [h] at hg
    | some t => exact (C.eval_iff_nonempty_proofTree g).mpr ⟨t⟩
  have hEq : S = T := Finset.eq_of_subset_of_card_le hSub (by
    simpa [S, T, circuitLayerCount] using hcnt.ge)
  have hiff : ∀ g : Fin N, C.layer g = l → ((sel g).isSome ↔ C.Eval g) := by
    intro g hgl
    have := Finset.ext_iff.mp hEq g
    simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, hgl] at this
    exact this
  refine ⟨hiff, fun g t hgl hsel => ?_⟩
  have hle : ∀ x ∈ S, minTreeWeight C w x ≤
      match sel x with | some tx => tx.weight w | none => 0 := by
    intro x hx
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    cases h : sel x with
    | none => simp [h] at hx
    | some tx => exact minTreeWeight_le C w tx
  have hsumEq : (∑ x ∈ S, minTreeWeight C w x) =
      ∑ x ∈ S, match sel x with | some tx => tx.weight w | none => 0 := by
    calc (∑ x ∈ S, minTreeWeight C w x)
        = ∑ x ∈ T, minTreeWeight C w x := by rw [hEq]
      _ = circuitLayerWeightSum C w l := rfl
      _ = ∑ x ∈ S, match sel x with | some tx => tx.weight w | none => 0 := hsum.symm
  have hmem : g ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hgl, hsel, Option.isSome_some]
  have hEqAt := (Finset.sum_eq_sum_iff_of_le hle).mp hsumEq g hmem
  rw [hsel] at hEqAt
  exact ⟨(isMinOn_iff_weight_eq_minTreeWeight C w t).mpr hEqAt.symm, hEqAt.symm⟩

/-- Exact recurrence for `minTreeWeight` on leaves, AND gates, and OR gates. -/
theorem minTreeWeight_leaf {g : Fin N} (hk : C.kind g = .leaf true) :
    minTreeWeight C w g = w g := by
  have hev : C.Eval g := (C.eval_leaf hk).mpr rfl
  obtain ⟨t, ht⟩ := exists_proofTree_minTreeWeight C w hev
  cases t with
  | leaf _ => simpa [ProofTree.weight] using ht.symm
  | _ => cases hk.symm.trans ‹_›

theorem minTreeWeight_andUnary {g c : Fin N} (hk : C.kind g = .and (.unary c)) (hc : C.Eval c) :
    minTreeWeight C w g = w g + minTreeWeight C w c := by
  have hev : C.Eval g := (C.eval_andUnary hk).mpr hc
  obtain ⟨tc, htc⟩ := exists_proofTree_minTreeWeight C w hc
  obtain ⟨tg, htg⟩ := exists_proofTree_minTreeWeight C w hev
  have hle1 : minTreeWeight C w g ≤ w g + minTreeWeight C w c := by
    rw [← htc]
    exact minTreeWeight_le C w (.andUnary hk tc)
  have hle2 : w g + minTreeWeight C w c ≤ minTreeWeight C w g := by
    cases tg with
    | andUnary hk' sub =>
      cases hk.symm.trans hk'
      rw [← htg]; simp only [ProofTree.weight]
      exact Nat.add_le_add_left (minTreeWeight_le C w sub) _
    | _ => cases hk.symm.trans ‹_›
  exact le_antisymm hle1 hle2

theorem minTreeWeight_andBinary {g l r : Fin N} (hk : C.kind g = .and (.binary l r))
    (hl : C.Eval l) (hr : C.Eval r) :
    minTreeWeight C w g = w g + minTreeWeight C w l + minTreeWeight C w r := by
  have hev : C.Eval g := (C.eval_andBinary hk).mpr ⟨hl, hr⟩
  obtain ⟨tl, htl⟩ := exists_proofTree_minTreeWeight C w hl
  obtain ⟨tr, htr⟩ := exists_proofTree_minTreeWeight C w hr
  obtain ⟨tg, htg⟩ := exists_proofTree_minTreeWeight C w hev
  have hle1 : minTreeWeight C w g ≤ w g + minTreeWeight C w l + minTreeWeight C w r := by
    rw [← htl, ← htr]
    exact minTreeWeight_le C w (.andBinary hk tl tr)
  have hle2 : w g + minTreeWeight C w l + minTreeWeight C w r ≤ minTreeWeight C w g := by
    cases tg with
    | andBinary hk' tl' tr' =>
      cases hk.symm.trans hk'
      rw [← htg]; simp only [ProofTree.weight]
      exact Nat.add_le_add (Nat.add_le_add_left (minTreeWeight_le C w tl') _)
        (minTreeWeight_le C w tr')
    | _ => cases hk.symm.trans ‹_›
  exact le_antisymm hle1 hle2

/-- Best-child scanner state `(found, bestW, tie)` scanning children `c < m` of OR gate `g`. -/
@[expose] def updateBestChild (st : Bool × ℕ × Bool) (wChild : ℕ) : Bool × ℕ × Bool :=
  let (found, bestW, tie) := st
  if !found then (true, wChild, false)
  else if wChild < bestW then (true, wChild, false)
  else if wChild = bestW then (true, bestW, true)
  else (true, bestW, tie)

/-- Prefix scan over children `c < m` of an OR gate `g`, tracking `(found, bestW, tie)`. -/
noncomputable def bestChildPrefix (g : Fin N) : ℕ → Bool × ℕ × Bool
  | 0 => (false, 0, false)
  | m + 1 =>
    let prev := bestChildPrefix g m
    if hm : m < N then
      let _ := Classical.propDecidable (C.orChild g ⟨m, hm⟩ ∧ C.Eval ⟨m, hm⟩)
      if C.orChild g ⟨m, hm⟩ ∧ C.Eval ⟨m, hm⟩ then
        updateBestChild prev (minTreeWeight C w ⟨m, hm⟩)
      else prev
    else prev

theorem bestChildPrefix_zero (g : Fin N) :
    bestChildPrefix C w g 0 = (false, 0, false) := by
  unfold bestChildPrefix; rfl

theorem bestChildPrefix_succ_of_eval (g : Fin N) {m : ℕ} (hm : m < N)
    (hch : C.orChild g ⟨m, hm⟩) (hev : C.Eval ⟨m, hm⟩) :
    bestChildPrefix C w g (m + 1) =
      updateBestChild (bestChildPrefix C w g m) (minTreeWeight C w ⟨m, hm⟩) := by
  conv_lhs => unfold bestChildPrefix
  simp only [hm, ↓reduceDIte, hch, hev, and_self, ↓reduceIte]

theorem bestChildPrefix_succ_of_not (g : Fin N) {m : ℕ} (hm : m < N)
    (hnot : ¬ (C.orChild g ⟨m, hm⟩ ∧ C.Eval ⟨m, hm⟩)) :
    bestChildPrefix C w g (m + 1) = bestChildPrefix C w g m := by
  conv_lhs => unfold bestChildPrefix
  simp only [hm, ↓reduceDIte, hnot, ↓reduceIte]

theorem bestChildPrefix_fst_false_snd (g : Fin N) (m : ℕ)
    (hf : (bestChildPrefix C w g m).1 = false) :
    (bestChildPrefix C w g m).2.1 = 0 := by
  have htr : ∀ st x, (updateBestChild st x).1 = true := by
    rintro ⟨f0, b0, t0⟩ x
    cases f0 <;> simp only [updateBestChild, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte]
    split_ifs <;> rfl
  induction m with
  | zero => rw [bestChildPrefix_zero]
  | succ m ih =>
    by_cases hm : m < N
    · by_cases hce : C.orChild g ⟨m, hm⟩ ∧ C.Eval ⟨m, hm⟩
      · rw [bestChildPrefix_succ_of_eval C w g hm hce.1 hce.2] at hf
        rw [htr] at hf; cases hf
      · rw [bestChildPrefix_succ_of_not C w g hm hce] at hf ⊢
        exact ih hf
    · have hEq : bestChildPrefix C w g (m + 1) = bestChildPrefix C w g m := by
        conv_lhs => unfold bestChildPrefix
        simp only [hm, ↓reduceDIte]
      rw [hEq] at hf ⊢
      exact ih hf

theorem bestChildPrefix_spec (g : Fin N) (m : ℕ) :
    let (found, bestW, tie) := bestChildPrefix C w g m
    (found = true ↔ ∃ c : Fin N, c.val < m ∧ C.orChild g c ∧ C.Eval c) ∧
    (found = true →
      (∃ c : Fin N, c.val < m ∧ C.orChild g c ∧ C.Eval c ∧ minTreeWeight C w c = bestW) ∧
      (∀ c : Fin N, c.val < m → C.orChild g c → C.Eval c → bestW ≤ minTreeWeight C w c) ∧
      (tie = false ↔
        ∀ c₁ c₂ : Fin N, c₁.val < m → c₂.val < m →
          C.orChild g c₁ → C.orChild g c₂ → C.Eval c₁ → C.Eval c₂ →
          minTreeWeight C w c₁ = bestW → minTreeWeight C w c₂ = bestW → c₁ = c₂)) := by
  induction m with
  | zero =>
    simp [bestChildPrefix]
  | succ m ih =>
    rcases hp : bestChildPrefix C w g m with ⟨f, bW, ti⟩
    rw [hp] at ih
    dsimp only at ih
    unfold bestChildPrefix
    rw [hp]
    by_cases hm : m < N
    · simp only [hm, ↓reduceDIte]
      by_cases hch : C.orChild g ⟨m, hm⟩ ∧ C.Eval ⟨m, hm⟩
      · simp only [hch, and_self, ↓reduceIte]
        unfold updateBestChild
        by_cases hf : f = false
        · subst hf
          have hno : ∀ c : Fin N, c.val < m → C.orChild g c → ¬ C.Eval c := fun c hcm hgc hevc =>
            by have := ih.1.mpr ⟨c, hcm, hgc, hevc⟩; simp at this
          simp only [Bool.not_false, ↓reduceIte]
          refine ⟨⟨fun _ => ⟨⟨m, hm⟩, Nat.lt_succ_self m, hch.1, hch.2⟩, fun _ => trivial⟩,
            fun _ => ⟨⟨⟨m, hm⟩, Nat.lt_succ_self m, hch.1, hch.2, rfl⟩, ?_, ?_⟩⟩
          · intro c hcm hgc hevc
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hcm) with hlt | heq
            · exact absurd hevc (hno c hlt hgc)
            · have hc : c = ⟨m, hm⟩ := Fin.ext heq; subst hc; exact le_rfl
          · refine ⟨fun _ c₁ c₂ h1 h2 hc1 hc2 he1 he2 _ _ => ?_, fun _ => trivial⟩
            have heq1 : c₁ = ⟨m, hm⟩ := Fin.ext (by
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | h
              · exact absurd he1 (hno c₁ hlt hc1)
              · exact h)
            have heq2 : c₂ = ⟨m, hm⟩ := Fin.ext (by
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with hlt | h
              · exact absurd he2 (hno c₂ hlt hc2)
              · exact h)
            rw [heq1, heq2]
        · have hfT : f = true := Bool.eq_true_of_not_eq_false hf
          subst hfT
          obtain ⟨⟨c0, hc0lt, hc0ch, hc0ev, hc0w⟩, hminPrev, htiePrev⟩ := ih.2 rfl
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hltW : minTreeWeight C w ⟨m, hm⟩ < bW
          · simp only [hltW, ↓reduceIte]
            refine ⟨⟨fun _ => ⟨⟨m, hm⟩, Nat.lt_succ_self m, hch.1, hch.2⟩, fun _ => trivial⟩,
              fun _ => ⟨⟨⟨m, hm⟩, Nat.lt_succ_self m, hch.1, hch.2, rfl⟩, ?_, ?_⟩⟩
            · intro c hcm hgc hevc
              rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hcm) with hlt | heq
              · exact le_trans hltW.le (hminPrev c hlt hgc hevc)
              · have hc : c = ⟨m, hm⟩ := Fin.ext heq; subst hc; exact le_rfl
            · refine ⟨fun _ c₁ c₂ h1 h2 hc1 hc2 he1 he2 hw1 hw2 => ?_, fun _ => trivial⟩
              have heq1 : c₁ = ⟨m, hm⟩ := Fin.ext (by
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | h
                · have := hminPrev c₁ hlt hc1 he1; omega
                · exact h)
              have heq2 : c₂ = ⟨m, hm⟩ := Fin.ext (by
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with hlt | h
                · have := hminPrev c₂ hlt hc2 he2; omega
                · exact h)
              rw [heq1, heq2]
          · by_cases heqW : minTreeWeight C w ⟨m, hm⟩ = bW
            · simp only [hltW, ↓reduceIte]
              rw [ite_eq_left_iff.mpr fun h => absurd heqW h]
              dsimp only
              refine ⟨⟨fun _ => ⟨⟨m, hm⟩, Nat.lt_succ_self m, hch.1, hch.2⟩, fun _ => rfl⟩,
                fun _ => ⟨⟨c0, Nat.lt_succ_of_lt hc0lt, hc0ch, hc0ev, hc0w⟩, ?_, ?_⟩⟩
              · intro c hcm hgc hevc
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hcm) with hlt | heq
                · exact hminPrev c hlt hgc hevc
                · have hc : c = ⟨m, hm⟩ := Fin.ext heq; subst hc; omega
              · constructor
                · intro h; simp at h
                · intro hall
                  have hne : c0 ≠ ⟨m, hm⟩ := fun h => by
                    have : c0.val = m := congrArg Fin.val h; omega
                  exact absurd (hall c0 ⟨m, hm⟩ (Nat.lt_succ_of_lt hc0lt) (Nat.lt_succ_self m)
                    hc0ch hch.1 hc0ev hch.2 hc0w heqW) hne
            · simp only [hltW, heqW, ↓reduceIte]
              refine ⟨⟨fun _ => ⟨c0, Nat.lt_succ_of_lt hc0lt, hc0ch, hc0ev⟩, fun _ => trivial⟩,
                fun _ => ⟨⟨c0, Nat.lt_succ_of_lt hc0lt, hc0ch, hc0ev, hc0w⟩, ?_, ?_⟩⟩
              · intro c hcm hgc hevc
                rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hcm) with hlt | heq
                · exact hminPrev c hlt hgc hevc
                · have hc : c = ⟨m, hm⟩ := Fin.ext heq; subst hc; omega
              · rw [htiePrev]
                constructor
                · intro hall c₁ c₂ h1 h2 hc1 hc2 he1 he2 hw1 hw2
                  have h1' : c₁.val < m := by
                    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | h
                    · exact hlt
                    · have hc : c₁ = ⟨m, hm⟩ := Fin.ext h; subst hc; exact absurd hw1 heqW
                  have h2' : c₂.val < m := by
                    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h2) with hlt | h
                    · exact hlt
                    · have hc : c₂ = ⟨m, hm⟩ := Fin.ext h; subst hc; exact absurd hw2 heqW
                  exact hall c₁ c₂ h1' h2' hc1 hc2 he1 he2 hw1 hw2
                · intro hall c₁ c₂ h1 h2 hc1 hc2 he1 he2 hw1 hw2
                  exact hall c₁ c₂ (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2)
                    hc1 hc2 he1 he2 hw1 hw2
      · simp only [hch, ↓reduceIte]
        have hlt_iff : ∀ c : Fin N, C.orChild g c → C.Eval c → (c.val < m + 1 ↔ c.val < m) := by
          intro c hgc hevc
          constructor
          · intro h1
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h1) with hlt | heq
            · exact hlt
            · have hc : c = ⟨m, hm⟩ := Fin.ext heq; subst hc; exact absurd ⟨hgc, hevc⟩ hch
          · exact Nat.lt_succ_of_lt
        refine ⟨ih.1.trans ⟨fun ⟨c, h1, h2, h3⟩ => ⟨c, Nat.lt_succ_of_lt h1, h2, h3⟩,
            fun ⟨c, h1, h2, h3⟩ => ⟨c, (hlt_iff c h2 h3).mp h1, h2, h3⟩⟩, fun hf => ?_⟩
        obtain ⟨⟨c0, hc01, hc02, hc03, hc04⟩, hminPrev, htiePrev⟩ := ih.2 hf
        refine ⟨⟨c0, Nat.lt_succ_of_lt hc01, hc02, hc03, hc04⟩,
          fun c h1 h2 h3 => hminPrev c ((hlt_iff c h2 h3).mp h1) h2 h3,
          htiePrev.trans ⟨fun hall c₁ c₂ h1 h2 hc1 hc2 he1 he2 hw1 hw2 =>
            hall c₁ c₂ ((hlt_iff c₁ hc1 he1).mp h1) ((hlt_iff c₂ hc2 he2).mp h2)
              hc1 hc2 he1 he2 hw1 hw2,
            fun hall c₁ c₂ h1 h2 hc1 hc2 he1 he2 hw1 hw2 =>
            hall c₁ c₂ (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2)
              hc1 hc2 he1 he2 hw1 hw2⟩⟩
    · simp only [hm, ↓reduceDIte]
      have hlt_iff : ∀ c : Fin N, c.val < m + 1 ↔ c.val < m := fun c => by have := c.isLt; omega
      refine ⟨ih.1.trans ⟨fun ⟨c, h1, h2, h3⟩ => ⟨c, Nat.lt_succ_of_lt h1, h2, h3⟩,
          fun ⟨c, h1, h2, h3⟩ => ⟨c, (hlt_iff c).mp h1, h2, h3⟩⟩, fun hf => ?_⟩
      obtain ⟨⟨c0, hc01, hc02, hc03, hc04⟩, hminPrev, htiePrev⟩ := ih.2 hf
      refine ⟨⟨c0, Nat.lt_succ_of_lt hc01, hc02, hc03, hc04⟩,
        fun c h1 h2 h3 => hminPrev c ((hlt_iff c).mp h1) h2 h3,
        htiePrev.trans ⟨fun hall c₁ c₂ h1 h2 hc1 hc2 he1 he2 hw1 hw2 =>
          hall c₁ c₂ ((hlt_iff c₁).mp h1) ((hlt_iff c₂).mp h2) hc1 hc2 he1 he2 hw1 hw2,
          fun hall c₁ c₂ h1 h2 hc1 hc2 he1 he2 hw1 hw2 =>
          hall c₁ c₂ (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2) hc1 hc2 he1 he2 hw1 hw2⟩⟩

theorem minTreeWeight_or_eq {g : Fin N} (hk : C.kind g = .or) (hg : C.Eval g) :
    minTreeWeight C w g = w g + (bestChildPrefix C w g N).2.1 := by
  have hsp := bestChildPrefix_spec C w g N
  rcases hp : bestChildPrefix C w g N with ⟨f, bW, ti⟩
  rw [hp] at hsp
  dsimp only at hsp ⊢
  obtain ⟨c1, hc1, hev1⟩ := (C.eval_or hk).mp hg
  have hf : f = true := hsp.1.mpr ⟨c1, c1.isLt, hc1, hev1⟩
  obtain ⟨⟨c0, _, hc0, hev0, hc0w⟩, hmin, _⟩ := hsp.2 hf
  obtain ⟨t0, ht0⟩ := exists_proofTree_minTreeWeight C w hev0
  obtain ⟨tg, htg⟩ := exists_proofTree_minTreeWeight C w hg
  have hle1 : minTreeWeight C w g ≤ w g + bW := by
    rw [← hc0w, ← ht0]
    exact minTreeWeight_le C w (.orChoice hk hc0 t0)
  have hle2 : w g + bW ≤ minTreeWeight C w g := by
    cases tg with
    | orChoice hk' hch sub =>
      have hevs : C.Eval _ := (C.eval_iff_nonempty_proofTree _).mpr ⟨sub⟩
      have h1 := hmin _ (Fin.isLt _) hch hevs
      have h2 := minTreeWeight_le C w sub
      rw [← htg]; simp only [ProofTree.weight]; omega
    | _ => cases hk.symm.trans ‹_›
  exact le_antisymm hle1 hle2

/-- Inductive characterization of OR-layer isolation via `bestChildPrefix`: assuming `w` is already
min-isolating on `V_{≤ l}` with `l` odd, `w` is min-isolating on `V_{≤ l + 1}` iff every true OR
gate `g` at layer `l + 1` has `(bestChildPrefix C w g N).2.2 = false` (no tie). -/
theorem isMinIsolatingLe_or_iff_no_tie (hnorm : C.InNormalForm) {l : ℕ} (hodd : Odd l)
    (hprev : IsMinIsolatingLe C w l) :
    IsMinIsolatingLe C w (l + 1) ↔
      ∀ g : Fin N, C.layer g = l + 1 → C.Eval g → (bestChildPrefix C w g N).2.2 = false := by
  constructor
  · intro hiso g hgl hevg
    have hpos : 0 < C.layer g := by omega
    have heven : Even (C.layer g) := by rcases hodd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    have hk : C.kind g = .or := hnorm.or_of_pos_even hpos heven
    have hsp := bestChildPrefix_spec C w g N
    rcases hp : bestChildPrefix C w g N with ⟨f, bW, ti⟩
    rw [hp] at hsp
    dsimp only at hsp ⊢
    obtain ⟨c1, hc1, hev1⟩ := (C.eval_or hk).mp hevg
    have hf : f = true := hsp.1.mpr ⟨c1, c1.isLt, hc1, hev1⟩
    obtain ⟨_, hmin, htie⟩ := hsp.2 hf
    rw [htie]
    intro u v _ _ hu hv hevu hevv hwu hwv
    exact isMinIsolatingLe_or_unique_min_child hiso hgl hk hu hv hevu hevv
      (fun c hgc hevc => hwu ▸ hmin c c.isLt hgc hevc)
      (fun c hgc hevc => hwv ▸ hmin c c.isLt hgc hevc)
  · intro hnotie g hgl hevg
    rcases Nat.lt_or_eq_of_le hgl with hlt | heq
    · exact hprev g (by omega) hevg
    · have hpos : 0 < C.layer g := by omega
      have heven : Even (C.layer g) := by rcases hodd with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
      have hk : C.kind g = .or := hnorm.or_of_pos_even hpos heven
      have hsp := bestChildPrefix_spec C w g N
      rcases hp : bestChildPrefix C w g N with ⟨f, bW, ti⟩
      rw [hp] at hsp
      dsimp only at hsp
      have hti : ti = false := by have := hnotie g heq hevg; rw [hp] at this; exact this
      obtain ⟨c1, hc1, hev1⟩ := (C.eval_or hk).mp hevg
      have hf : f = true := hsp.1.mpr ⟨c1, c1.isLt, hc1, hev1⟩
      obtain ⟨_, hmin, htie⟩ := hsp.2 hf
      have huniqChild := htie.mp hti
      obtain ⟨t₀, ht₀⟩ := exists_proofTree_minTreeWeight C w hevg
      have ht₀Min : IsMinOn (ProofTree.weight w) Set.univ t₀ :=
        (isMinOn_iff_weight_eq_minTreeWeight C w t₀).mpr ht₀
      have hminW : minTreeWeight C w g = w g + bW := by
        have h1 := minTreeWeight_or_eq C w hk hevg
        rw [hp] at h1; exact h1
      refine ⟨t₀, ht₀Min, fun t ht => ?_⟩
      cases t₀ with
      | @orChoice _ u hk₁ hu sub₁ =>
        cases t with
        | @orChoice _ v hk₂ hv sub₂ =>
          have hlu : C.layer u = l := by have := C.layer_orChild hk₁ hu; omega
          have hlv : C.layer v = l := by have := C.layer_orChild hk₂ hv; omega
          have hsub₁ := isMinOn_orChoice_sub w hk₁ hu ht₀Min
          have hsub₂ := isMinOn_orChoice_sub w hk₂ hv ht
          have hevu : C.Eval u := (C.eval_iff_nonempty_proofTree u).mpr ⟨sub₁⟩
          have hevv : C.Eval v := (C.eval_iff_nonempty_proofTree v).mpr ⟨sub₂⟩
          have hwu : minTreeWeight C w u = bW := by
            have h1 := (isMinOn_iff_weight_eq_minTreeWeight C w (.orChoice hk₁ hu sub₁)).mp ht₀Min
            have h2 := (isMinOn_iff_weight_eq_minTreeWeight C w sub₁).mp hsub₁
            simp only [ProofTree.weight, hminW, h2] at h1; omega
          have hwv : minTreeWeight C w v = bW := by
            have h1 := (isMinOn_iff_weight_eq_minTreeWeight C w (.orChoice hk₂ hv sub₂)).mp ht
            have h2 := (isMinOn_iff_weight_eq_minTreeWeight C w sub₂).mp hsub₂
            simp only [ProofTree.weight, hminW, h2] at h1; omega
          have huv : u = v := huniqChild u v u.isLt v.isLt hu hv hevu hevv hwu hwv
          subst huv
          obtain ⟨_, _, huniq⟩ := hprev u hlu.le hevu
          have hsubEq : sub₂ = sub₁ := (huniq sub₂ hsub₂).trans (huniq sub₁ hsub₁).symm
          subst hsubEq
          rfl
        | _ => cases hk.symm.trans ‹_›
      | _ => cases hk.symm.trans ‹_›

end CircuitDoubleCountMath

end Papers.arxiv_2512_09374
