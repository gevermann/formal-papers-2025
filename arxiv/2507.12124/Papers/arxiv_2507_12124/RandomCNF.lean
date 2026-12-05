module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artur Riazanov, Anastasia Sofronova, Dmitry
   Sokolov, Weiqiang Yuan, "Searching for Falsified Clause in Random (log n)-CNFs is Hard for
   Randomized Communication", arXiv:2507.12124, https://arxiv.org/abs/2507.12124. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12124.ExpanderClosure
public import Papers.arxiv_2507_12124.GoodPartition
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear randomized communication lower bound for random `(log n)`-CNFs

This module derives the main theorem of arXiv:2507.12124 (`th:main-random`, Section 1.1 and
Section 3.1) from the bipartite expander CNF lower bound (`thm:bipartite-main`) and the good
random partition lemma (`lem:partition`), via Yao's averaging argument in
`Cslib.Communication.PublicCoin`.

## Main results

* `large_width_protocol_success_le`: direct leaf-counting upper bound `2 ^ d * 2 ^ (-Δ)` for any
  `Δ`-CNF and any variable partition, covering the large-width regime `Δ > c₀ n`.
* `good_partition_protocol_success_le`: reduction from a `(1 / 10, c_sat, r)`-good partition to
  `bipartite_cnf_communication_bound` (`random-cnf-cc.tex:130-149`).
* `le_publicCoin_ecomplexity_of_det_success_lt`: Yao's distributional-to-randomized bridge using
  `Cslib.Communication.PublicCoin.Solves.exists_distributionalError_le`.
* `main_random_cnf_communication_lower_bound`: **Main Theorem (`th:main-random`)** — for any
  `c ≥ 160`, `α > 0`, `ε < 1 - exp (-5)` (in particular any `ε ≤ 99 / 100`), `c log₂ n ≤ Δ n ≤ n`,
  and `m n ≤ α * n * 2 ^ (Δ n)`, w.h.p. over `(φ, A)` the public-coin randomized communication
  complexity of `Search_φ` is `Ω(n)`.
* `main_random_cnf_privateCoin_lower_bound`, `main_random_cnf_det_lower_bound`: immediate
  corollaries for private-coin randomized and deterministic communication complexity.
* Concrete non-degenerate joint-hypothesis non-vacuity witnesses for the main theorems.
-/

public section

namespace Papers.arxiv_2507_12124

open Cslib Cslib.Communication Cslib.Probability Filter Topology

/-! ### Protocol output-mapping, depth padding, and Yao's bridge -/

section ProtocolHelpers

variable {X Y Z Z' : Type*}

/-- Post-compose the output of a deterministic protocol with `f : Z → Z'`. -/
private def mapOut (f : Z → Z') : Protocol X Y Z → Protocol X Y Z'
  | .output z => .output (f z)
  | .alice send p₀ p₁ => .alice send (mapOut f p₀) (mapOut f p₁)
  | .bob send p₀ p₁ => .bob send (mapOut f p₀) (mapOut f p₁)

private theorem run_mapOut (f : Z → Z') (p : Protocol X Y Z) (x : X) (y : Y) :
    (mapOut f p).run x y = f (p.run x y) := by
  induction p with
  | output z => rfl
  | alice send p₀ p₁ ih₀ ih₁ =>
    simp only [mapOut, Protocol.run_alice]
    cases send x <;> simp [ih₀, ih₁]
  | bob send p₀ p₁ ih₀ ih₁ =>
    simp only [mapOut, Protocol.run_bob]
    cases send y <;> simp [ih₀, ih₁]

private theorem depth_mapOut (f : Z → Z') (p : Protocol X Y Z) :
    (mapOut f p).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [mapOut, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [mapOut, ih₀, ih₁]

/-- Add `k` dummy communication steps without changing the computed output. -/
private def padBy : ℕ → Protocol X Y Z → Protocol X Y Z
  | 0, p => p
  | k + 1, p => .alice (fun _ ↦ false) (padBy k p) (padBy k p)

private theorem run_padBy (k : ℕ) (p : Protocol X Y Z) (x : X) (y : Y) :
    (padBy k p).run x y = p.run x y := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [padBy, Protocol.run_alice] using ih

private theorem depth_padBy (k : ℕ) (p : Protocol X Y Z) :
    (padBy k p).depth = p.depth + k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [padBy, ih]; omega

/-- Pad a deterministic protocol to depth `max p.depth k` without changing its output. -/
private def padDepth (k : ℕ) (p : Protocol X Y Z) : Protocol X Y Z :=
  padBy (k - p.depth) p

private theorem run_padDepth (k : ℕ) (p : Protocol X Y Z) (x : X) (y : Y) :
    (padDepth k p).run x y = p.run x y :=
  run_padBy _ p x y

private theorem depth_padDepth (k : ℕ) (p : Protocol X Y Z) :
    (padDepth k p).depth = max p.depth k := by
  rw [padDepth, depth_padBy]
  omega

/-- **Yao's distributional-to-randomized lower bound bridge**:
if every deterministic protocol of depth `< D` succeeds on relation `R` with probability strictly
less than `1 - ε` under a distribution `ν` on `X × Y`, then the public-coin `ε`-error
communication complexity of `R` on `Set.univ × Set.univ` is at least `D`. -/
theorem le_publicCoin_ecomplexity_of_det_success_lt {D : ℕ} {ε : ℝ}
    (ν : PMF (X × Y)) (R : X → Y → Z → Prop)
    (hdet : ∀ p : Protocol X Y Z, p.depth < D →
      (ν.toOuterMeasure { q | R q.1 q.2 (p.run q.1 q.2) }).toReal < 1 - ε) :
    (D : ℕ∞) ≤ PublicCoin.ecomplexity ε R Set.univ Set.univ := by
  rw [PublicCoin.le_ecomplexity_iff]
  intro μ hμ
  by_contra hlt
  push Not at hlt
  obtain ⟨p, hp_supp, hp_err⟩ := hμ.exists_distributionalError_le ν (fun _ _ ↦ ⟨trivial, trivial⟩)
  have hp_depth_enat : (p.depth : ℕ∞) < (D : ℕ∞) :=
    (PublicCoin.depth_le_depth hp_supp).trans_lt hlt
  have hp_depth : p.depth < D := Nat.cast_lt.mp hp_depth_enat
  have hsucc := hdet p hp_depth
  have hcompl := PMF.toOuterMeasure_toReal_add_compl ν { q | R q.1 q.2 (p.run q.1 q.2) }
  have herr_eq : p.distributionalError ν R =
      (ν.toOuterMeasure { q | R q.1 q.2 (p.run q.1 q.2) }ᶜ).toReal := rfl
  rw [herr_eq] at hp_err
  linarith

end ProtocolHelpers

/-! ### Direct leaf-counting bound for large widths -/

section LargeWidth

/-- Under a fixed partition `(A, Aᶜ)`, exactly `2 ^ (n - Δ)` input pairs `(x, y)` falsify any
given `Δ`-clause `c`. -/
private theorem card_falsified_combineAssignment_eq {n Δ : ℕ} (c : KClause n Δ)
    (A : Finset (Fin n)) :
    (Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
      c.eval (combineAssignment A xy.1 xy.2) = false).card = 2 ^ (n - Δ) := by
  classical
  have heq : (Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
        c.eval (combineAssignment A xy.1 xy.2) = false).card =
      Fintype.card ((c.varsᶜ : Finset (Fin n)) → Bool) := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun xy j ↦ combineAssignment A xy.1.1 xy.1.2 j.1
        invFun := fun f ↦
          let σ : BitString n := fun j ↦
            if hj : j ∈ c.vars then !c.sign j else f ⟨j, Finset.mem_compl.mpr hj⟩
          ⟨(A.restrict σ, Aᶜ.restrict σ), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [KClause.eval_eq_false_iff]
            intro v hv
            by_cases hvA : v ∈ A
            · simp [combineAssignment_of_mem, σ, hvA, hv]
            · simp [combineAssignment_of_not_mem, σ, hvA, hv]⟩⟩
        left_inv := fun ⟨⟨x, y⟩, hxy⟩ ↦ by
          have hf := (KClause.eval_eq_false_iff c (combineAssignment A x y)).mp
            (Finset.mem_filter.mp hxy).2
          apply Subtype.ext
          ext ⟨j, hj⟩
          · by_cases hjc : j ∈ c.vars
            · have := hf j hjc
              rw [combineAssignment_of_mem x y hj] at this
              simp [hjc, this]
            · simp [hjc, combineAssignment_of_mem x y hj]
          · have hjA : j ∉ A := Finset.mem_compl.mp hj
            by_cases hjc : j ∈ c.vars
            · have := hf j hjc
              rw [combineAssignment_of_not_mem x y hjA] at this
              simp [hjc, this]
            · simp [hjc, combineAssignment_of_not_mem x y hjA]
        right_inv := fun f ↦ by
          funext ⟨j, hj⟩
          have hjc : j ∉ c.vars := Finset.mem_compl.mp hj
          by_cases hjA : j ∈ A
          · simp [combineAssignment_of_mem, hjA, hjc]
          · simp [combineAssignment_of_not_mem, hjA, hjc] }
  rw [heq, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_compl,
    Fintype.card_fin, c.card_vars]

/-- **Direct leaf-counting success bound for any `Δ`-CNF and any partition**:
for any `m`-clause `Δ`-CNF `φ`, any variable subset `A ⊆ Fin n`, and any deterministic protocol
`p` of depth `d`, the probability over uniform `(x, y)` that `p` outputs a clause falsified by
`(x, y)` is at most `2 ^ d * 2 ^ (-Δ)`. -/
theorem large_width_protocol_success_le {m n Δ : ℕ} (φ : KCNF m n Δ) (A : Finset (Fin n))
    (p : Protocol (A → Bool) ((Aᶜ : Finset (Fin n)) → Bool) (Fin m)) :
    ((PMF.uniformOfFintype ((A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool))).toOuterMeasure
        { xy | searchRel φ A xy.1 xy.2 (p.run xy.1 xy.2) }).toReal ≤
      (2 : ℝ) ^ p.depth * (2 : ℝ) ^ (-(Δ : ℝ)) := by
  classical
  -- Extract `Δ ≤ n` from any output of `p`
  let i₀ : Fin m := p.run (fun _ ↦ false) (fun _ ↦ false)
  have hΔn : Δ ≤ n := by
    have h1 := Finset.card_le_univ (φ i₀).vars
    rw [(φ i₀).card_vars, Fintype.card_fin] at h1
    exact h1
  have hcard_le : ∀ q : Protocol (A → Bool) ((Aᶜ : Finset (Fin n)) → Bool) (Fin m),
      ((Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
          searchRel φ A xy.1 xy.2 (q.run xy.1 xy.2)).card : ℝ) ≤
        (2 : ℝ) ^ q.depth * (2 : ℝ) ^ (n - Δ) := by
    intro q
    induction q with
    | output i =>
      simp only [Protocol.depth_output, pow_zero, one_mul]
      have hcard : ((Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
            (φ i).eval (combineAssignment A xy.1 xy.2) = false).card : ℝ) = (2 : ℝ) ^ (n - Δ) := by
        rw [card_falsified_combineAssignment_eq (φ i) A, Nat.cast_pow, Nat.cast_ofNat]
      refine le_of_eq (Eq.trans ?_ hcard)
      congr 1
      refine congrArg Finset.card ?_
      ext xy
      simp only [Finset.mem_filter, Protocol.run_output, searchRel_iff]
    | alice send p₀ p₁ ih₀ ih₁ =>
      have hsub : (Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
            searchRel φ A xy.1 xy.2 ((Protocol.alice send p₀ p₁).run xy.1 xy.2)) ⊆
          (Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
            searchRel φ A xy.1 xy.2 (p₀.run xy.1 xy.2)) ∪
          (Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
            searchRel φ A xy.1 xy.2 (p₁.run xy.1 xy.2)) := by
        intro xy hxy
        have hs := (Finset.mem_filter.mp hxy).2
        rw [Protocol.run_alice] at hs
        cases hb : send xy.1 with
        | false =>
          rw [hb] at hs
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
        | true =>
          rw [hb] at hs
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
      have hc : ((Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
            searchRel φ A xy.1 xy.2 ((Protocol.alice send p₀ p₁).run xy.1 xy.2)).card : ℝ) ≤
          ((Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
            searchRel φ A xy.1 xy.2 (p₀.run xy.1 xy.2)).card : ℝ) +
          ((Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
            searchRel φ A xy.1 xy.2 (p₁.run xy.1 xy.2)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hpow0 : (2 : ℝ) ^ p₀.depth ≤ (2 : ℝ) ^ max p₀.depth p₁.depth :=
        pow_le_pow_right₀ one_le_two (le_max_left _ _)
      have hpow1 : (2 : ℝ) ^ p₁.depth ≤ (2 : ℝ) ^ max p₀.depth p₁.depth :=
        pow_le_pow_right₀ one_le_two (le_max_right _ _)
      rw [Protocol.depth_alice, pow_succ']
      have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (n - Δ) := by positivity
      nlinarith
    | bob send p₀ p₁ ih₀ ih₁ =>
      have hsub : (Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
            searchRel φ A xy.1 xy.2 ((Protocol.bob send p₀ p₁).run xy.1 xy.2)) ⊆
          (Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
            searchRel φ A xy.1 xy.2 (p₀.run xy.1 xy.2)) ∪
          (Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
            searchRel φ A xy.1 xy.2 (p₁.run xy.1 xy.2)) := by
        intro xy hxy
        have hs := (Finset.mem_filter.mp hxy).2
        rw [Protocol.run_bob] at hs
        cases hb : send xy.2 with
        | false =>
          rw [hb] at hs
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
        | true =>
          rw [hb] at hs
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩)
      have hc : ((Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
            searchRel φ A xy.1 xy.2 ((Protocol.bob send p₀ p₁).run xy.1 xy.2)).card : ℝ) ≤
          ((Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
            searchRel φ A xy.1 xy.2 (p₀.run xy.1 xy.2)).card : ℝ) +
          ((Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
            searchRel φ A xy.1 xy.2 (p₁.run xy.1 xy.2)).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hpow0 : (2 : ℝ) ^ p₀.depth ≤ (2 : ℝ) ^ max p₀.depth p₁.depth :=
        pow_le_pow_right₀ one_le_two (le_max_left _ _)
      have hpow1 : (2 : ℝ) ^ p₁.depth ≤ (2 : ℝ) ^ max p₀.depth p₁.depth :=
        pow_le_pow_right₀ one_le_two (le_max_right _ _)
      rw [Protocol.depth_bob, pow_succ']
      have hnonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (n - Δ) := by positivity
      nlinarith
  rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
  have hcard_dom : (Fintype.card ((A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool)) : ℝ) =
      (2 : ℝ) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_coe, Fintype.card_coe, ← pow_add, Finset.card_add_card_compl, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard_dom]
  have hdiv : (2 : ℝ) ^ (n - Δ) / (2 : ℝ) ^ n = (2 : ℝ) ^ (-(Δ : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (n - Δ), ← Real.rpow_natCast (2 : ℝ) n,
      ← Real.rpow_sub two_pos, Nat.cast_sub hΔn]
    congr 1; ring
  calc ((Finset.univ.filter fun xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) ↦
          xy ∈ { xy | searchRel φ A xy.1 xy.2 (p.run xy.1 xy.2) }).card : ℝ) / (2 : ℝ) ^ n
      ≤ ((2 : ℝ) ^ p.depth * (2 : ℝ) ^ (n - Δ)) / (2 : ℝ) ^ n := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        simpa only [Set.mem_ofPred_eq] using hcard_le p
    _ = (2 : ℝ) ^ p.depth * (2 : ℝ) ^ (-(Δ : ℝ)) := by rw [mul_div_assoc, hdiv]

end LargeWidth

/-! ### Reduction from a good partition to `bipartite_cnf_communication_bound` -/

section GoodPartitionReduction

/-- Pulling back a uniform pair `(x, y) : BitString n × BitString n` along
`(A.restrict, Aᶜ.restrict)` yields the uniform distribution on `(A → Bool) × (Aᶜ → Bool)`. -/
private theorem uniformOfFintype_map_restrict_pair {n : ℕ} (A : Finset (Fin n)) :
    (PMF.uniformOfFintype (BitString n × BitString n)).map
        (fun xy ↦ (A.restrict xy.1, (Aᶜ : Finset (Fin n)).restrict xy.2)) =
      PMF.uniformOfFintype ((A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool)) := by
  have h1 := PMF.uniformOfFintype_pi_map_restrict (ι := Fin n) (π := fun _ ↦ Bool) A
  have h2 := PMF.uniformOfFintype_pi_map_restrict (ι := Fin n) (π := fun _ ↦ Bool) Aᶜ
  rw [← PMF.uniformOfFintype_prod, ← PMF.uniformOfFintype_prod, ← h1, ← h2]
  simp only [_root_.PMF.map, Function.comp_def, _root_.PMF.bind_bind, _root_.PMF.pure_bind]

/-- **Reduction from a `(1 / 10, c_sat, r)`-good partition to `thm:bipartite-main`
(`random-cnf-cc.tex:130-149`)**:
for any formula `φ`, any `(1 / 10, c_sat, r)`-good partition `(A, Aᶜ)`, and any deterministic
protocol `p` satisfying `max p.depth 5 ≤ ((1 / 20) ^ 2 / 56) * r * Δ`, the success probability is
at most `2 * 2 ^ (-c_sat * Δ) + 1121 * max p.depth 5 * 2 ^ (-Δ / 80) + exp (-max p.depth 5)`. -/
theorem good_partition_protocol_success_le {m n r Δ : ℕ} {c_sat : ℝ}
    (φ : KCNF m n Δ) (A : Finset (Fin n)) (hgood : IsGoodPartition φ A (1 / 10) c_sat r)
    (p : Protocol (A → Bool) ((Aᶜ : Finset (Fin n)) → Bool) (Fin m))
    (hd : ((max p.depth 5 : ℕ) : ℝ) ≤ ((1 / 20 : ℝ) ^ 2 / 56) * r * Δ) :
    ((PMF.uniformOfFintype ((A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool))).toOuterMeasure
        { xy | searchRel φ A xy.1 xy.2 (p.run xy.1 xy.2) }).toReal ≤
      2 * (2 : ℝ) ^ (-c_sat * Δ) +
        (1 + 56 / (1 / 20 : ℝ)) * (max p.depth 5 : ℕ) * (2 : ℝ) ^ (-((1 / 20 : ℝ) * Δ / 4)) +
        Real.exp (-((max p.depth 5 : ℕ) : ℝ)) := by
  classical
  let E : Finset (Fin m) := errClauses φ A (1 / 10) ∪ errClauses φ Aᶜ (1 / 10)
  let μXY := PMF.uniformOfFintype ((A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool))
  let badA_ev : Set ((A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool)) :=
    { xy | ¬∀ i ∈ errClauses φ A (1 / 10), (φ i).satOn A xy.1 }
  let badB_ev : Set ((A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool)) :=
    { xy | ¬∀ i ∈ errClauses φ Aᶜ (1 / 10), (φ i).satOn Aᶜ xy.2 }
  -- Bound the two error-clause failure events via `hgood.whp_satA` and `hgood.whp_satB`
  have hbadA : (μXY.toOuterMeasure badA_ev).toReal ≤ (2 : ℝ) ^ (-c_sat * Δ) := by
    have hpre : badA_ev = Prod.fst ⁻¹' { x : A → Bool |
        ¬∀ i ∈ errClauses φ A (1 / 10), (φ i).satOn A x } := rfl
    rw [hpre, ← _root_.PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_prod_map_fst]
    have hcompl := PMF.toOuterMeasure_toReal_add_compl (PMF.uniformOfFintype (A → Bool))
      { x | ∀ i ∈ errClauses φ A (1 / 10), (φ i).satOn A x }
    have hsat := hgood.whp_satA
    have hceq : { x : A → Bool | ¬∀ i ∈ errClauses φ A (1 / 10), (φ i).satOn A x } =
        { x | ∀ i ∈ errClauses φ A (1 / 10), (φ i).satOn A x }ᶜ := rfl
    rw [hceq]
    linarith
  have hbadB : (μXY.toOuterMeasure badB_ev).toReal ≤ (2 : ℝ) ^ (-c_sat * Δ) := by
    have hpre : badB_ev = Prod.snd ⁻¹' { y : (Aᶜ : Finset (Fin n)) → Bool |
        ¬∀ i ∈ errClauses φ Aᶜ (1 / 10), (φ i).satOn Aᶜ y } := rfl
    rw [hpre, ← _root_.PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_prod_map_snd]
    have hcompl := PMF.toOuterMeasure_toReal_add_compl
      (PMF.uniformOfFintype ((Aᶜ : Finset (Fin n)) → Bool))
      { y | ∀ i ∈ errClauses φ Aᶜ (1 / 10), (φ i).satOn Aᶜ y }
    have hsat := hgood.whp_satB
    have hceq : { y : (Aᶜ : Finset (Fin n)) → Bool |
          ¬∀ i ∈ errClauses φ Aᶜ (1 / 10), (φ i).satOn Aᶜ y } =
        { y | ∀ i ∈ errClauses φ Aᶜ (1 / 10), (φ i).satOn Aᶜ y }ᶜ := rfl
    rw [hceq]
    linarith
  -- Case split on whether there are any clauses outside `E`
  by_cases hGne : Nonempty { i : Fin m // i ∉ E }
  · let m' : ℕ := Fintype.card { i : Fin m // i ∉ E }
    let e : Fin m' ≃ { i : Fin m // i ∉ E } := (Fintype.equivFin { i : Fin m // i ∉ E }).symm
    have hm'_pos : 0 < m' := Fintype.card_pos_iff.mpr hGne
    let j₀ : Fin m' := ⟨0, hm'_pos⟩
    let ψ : BipartiteCNF m' n :=
      { G₁ := ⟨fun j ↦ (φ (e j).1).vars ∩ A⟩
        G₂ := ⟨fun j ↦ (φ (e j).1).vars ∩ Aᶜ⟩
        sign₁ := fun j v ↦ (φ (e j).1).sign v
        sign₂ := fun j v ↦ (φ (e j).1).sign v }
    -- Transfer `(r, Δ, (1 / 20) Δ)`-expansion from `hgood.expA` and `hgood.expB`
    have hψG₁ : ψ.G₁.IsExpander r Δ (1 / 20) := by
      rw [BipartiteGraph.isExpander_iff]
      refine ⟨fun j ↦ ?_, fun S hS ↦ ?_⟩
      · have h1 := hgood.expA.card_neighbors_le (e j)
        simpa [ψ] using h1
      · let S' : Finset { i : Fin m // i ∉ E } := S.map e.toEmbedding
        have hS'_card : S'.card = S.card := Finset.card_map _
        have h1 := hgood.expA.card_neighborsSet_ge (hS'_card ▸ hS)
        have hnb :
            ((φ.graph.restrictRight A).deleteLeft E).neighborsSet S' = ψ.G₁.neighborsSet S := by
          ext v
          simp only [BipartiteGraph.mem_neighborsSet_iff, S', Finset.mem_map, Equiv.coe_toEmbedding,
            BipartiteGraph.deleteLeft_neighbors, BipartiteGraph.restrictRight_neighbors,
            KCNF.graph_neighbors, ψ]
          constructor
          · rintro ⟨_, ⟨j, hj, rfl⟩, hv⟩; exact ⟨j, hj, hv⟩
          · rintro ⟨j, hj, hv⟩; exact ⟨e j, ⟨j, hj, rfl⟩, hv⟩
        rw [hnb, hS'_card] at h1
        have hhalf : (1 / 10 : ℝ) / 2 = 1 / 20 := by norm_num
        rwa [hhalf] at h1
    have hψG₂ : ψ.G₂.IsExpander r Δ (1 / 20) := by
      rw [BipartiteGraph.isExpander_iff]
      refine ⟨fun j ↦ ?_, fun S hS ↦ ?_⟩
      · have h1 := hgood.expB.card_neighbors_le (e j)
        simpa [ψ] using h1
      · let S' : Finset { i : Fin m // i ∉ E } := S.map e.toEmbedding
        have hS'_card : S'.card = S.card := Finset.card_map _
        have h1 := hgood.expB.card_neighborsSet_ge (hS'_card ▸ hS)
        have hnb :
            ((φ.graph.restrictRight Aᶜ).deleteLeft E).neighborsSet S' = ψ.G₂.neighborsSet S := by
          ext v
          simp only [BipartiteGraph.mem_neighborsSet_iff, S', Finset.mem_map, Equiv.coe_toEmbedding,
            BipartiteGraph.deleteLeft_neighbors, BipartiteGraph.restrictRight_neighbors,
            KCNF.graph_neighbors, ψ]
          constructor
          · rintro ⟨_, ⟨j, hj, rfl⟩, hv⟩; exact ⟨j, hj, hv⟩
          · rintro ⟨j, hj, hv⟩; exact ⟨e j, ⟨j, hj, rfl⟩, hv⟩
        rw [hnb, hS'_card] at h1
        have hhalf : (1 / 10 : ℝ) / 2 = 1 / 20 := by norm_num
        rwa [hhalf] at h1
    -- Lift `p` to `BitString n × BitString n → Fin m'` and pad to depth `max p.depth 5`
    let proj : Fin m → Fin m' := fun i ↦ if hi : i ∈ E then j₀ else e.symm ⟨i, hi⟩
    let p' : Protocol (BitString n) (BitString n) (Fin m') :=
      padDepth 5 (mapOut proj (p.comap A.restrict (Aᶜ : Finset (Fin n)).restrict))
    have hp'_depth : p'.depth = max p.depth 5 := by
      simp [p', depth_padDepth, depth_mapOut, Protocol.depth_comap]
    have hp'_run : ∀ x y : BitString n,
        p'.run x y = proj (p.run (A.restrict x) ((Aᶜ : Finset (Fin n)).restrict y)) := by
      intro x y
      simp [p', run_padDepth, run_mapOut, Protocol.run_comap]
    have hbnd := bipartite_cnf_communication_bound (α := 1 / 20) (by norm_num) ψ hψG₁ hψG₂ p'
      (by
        have hmin : min (1 / 20 : ℝ) 1 = 1 / 20 := min_eq_left (by norm_num)
        rw [hmin, hp'_depth]
        exact hd)
    have hmin : min (1 / 20 : ℝ) 1 = 1 / 20 := min_eq_left (by norm_num)
    rw [hmin, hp'_depth] at hbnd
    -- Pull back the success event on `(A → Bool) × (Aᶜ → Bool)` to `BitString n × BitString n`
    let f : BitString n × BitString n → (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) :=
      fun xy ↦ (A.restrict xy.1, (Aᶜ : Finset (Fin n)).restrict xy.2)
    let μN := PMF.uniformOfFintype (BitString n × BitString n)
    have hpull : (μXY.toOuterMeasure { xy | searchRel φ A xy.1 xy.2 (p.run xy.1 xy.2) }).toReal =
        (μN.toOuterMeasure (f ⁻¹' { xy | searchRel φ A xy.1 xy.2 (p.run xy.1 xy.2) })).toReal := by
      dsimp only [μXY, μN, f]
      rw [← uniformOfFintype_map_restrict_pair A, _root_.PMF.toOuterMeasure_map_apply]
    have hpullA :
        (μN.toOuterMeasure (f ⁻¹' badA_ev)).toReal = (μXY.toOuterMeasure badA_ev).toReal := by
      dsimp only [μXY, μN, f]
      rw [← uniformOfFintype_map_restrict_pair A, _root_.PMF.toOuterMeasure_map_apply]
    have hpullB :
        (μN.toOuterMeasure (f ⁻¹' badB_ev)).toReal = (μXY.toOuterMeasure badB_ev).toReal := by
      dsimp only [μXY, μN, f]
      rw [← uniformOfFintype_map_restrict_pair A, _root_.PMF.toOuterMeasure_map_apply]
    have hsub : f ⁻¹' { xy | searchRel φ A xy.1 xy.2 (p.run xy.1 xy.2) } ⊆
        (f ⁻¹' badA_ev ∪ f ⁻¹' badB_ev) ∪
        { xy : BitString n × BitString n | ψ.clauseEval (p'.run xy.1 xy.2) xy.1 xy.2 = false } := by
      intro ⟨x, y⟩ hxy
      rw [Set.mem_preimage, Set.mem_ofPred_eq, searchRel_iff] at hxy
      set i : Fin m := p.run (A.restrict x) ((Aᶜ : Finset (Fin n)).restrict y)
      by_cases hiE : i ∈ E
      · rcases Finset.mem_union.mp hiE with hiA | hiB
        · left; left
          rw [Set.mem_preimage, Set.mem_ofPred_eq]
          intro hall
          have htrue := KClause.eval_combineAssignment_of_satOn (hall i hiA)
            ((Aᶜ : Finset (Fin n)).restrict y)
          rw [htrue] at hxy
          exact Bool.noConfusion hxy
        · left; right
          rw [Set.mem_preimage, Set.mem_ofPred_eq]
          intro hall
          have htrue := KClause.eval_combineAssignment_of_satOn_compl (hall i hiB) (A.restrict x)
          rw [htrue] at hxy
          exact Bool.noConfusion hxy
      · right
        rw [Set.mem_ofPred_eq, hp'_run x y]
        have hproj : proj i = e.symm ⟨i, hiE⟩ := by simp [proj, hiE]
        rw [hproj, BipartiteCNF.clauseEval_eq_false_iff]
        have heval := (KClause.eval_eq_false_iff (φ i)
          (combineAssignment A (A.restrict x) ((Aᶜ : Finset (Fin n)).restrict y))).mp hxy
        have he_eq : (e (e.symm ⟨i, hiE⟩)).1 = i := by simp
        refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
        · simp only [ψ, he_eq, Finset.mem_inter] at hv ⊢
          have h1 := heval v hv.1
          rwa [combineAssignment_of_mem _ _ hv.2] at h1
        · simp only [ψ, he_eq, Finset.mem_inter] at hv ⊢
          have h1 := heval v hv.1
          rwa [combineAssignment_of_not_mem _ _ (Finset.mem_compl.mp hv.2)] at h1
    have hmeas :
        (μN.toOuterMeasure (f ⁻¹' { xy | searchRel φ A xy.1 xy.2 (p.run xy.1 xy.2) })).toReal ≤
          (μN.toOuterMeasure (f ⁻¹' badA_ev)).toReal + (μN.toOuterMeasure (f ⁻¹' badB_ev)).toReal +
          (μN.toOuterMeasure
            { xy | ψ.clauseEval (p'.run xy.1 xy.2) xy.1 xy.2 = false }).toReal := by
      have h1 := (μN.toOuterMeasure.mono hsub).trans
        ((MeasureTheory.measure_union_le (μ := μN.toOuterMeasure) _ _).trans
          (add_le_add (MeasureTheory.measure_union_le (μ := μN.toOuterMeasure) _ _) le_rfl))
      have h2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
          ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩,
          PMF.toOuterMeasure_ne_top _ _⟩) h1
      rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr
          ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩)
          (PMF.toOuterMeasure_ne_top _ _),
        ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)] at h2
    rw [hpull]
    linarith [hmeas, hpullA, hpullB, hbadA, hbadB, hbnd]
  · -- Every clause lies in `E = Err_A ∪ Err_{Aᶜ}`, so success implies `badA_ev ∪ badB_ev`
    have hallE : ∀ i : Fin m, i ∈ E := fun i ↦ by
      by_contra hnot; exact hGne ⟨⟨i, hnot⟩⟩
    have hsub : { xy : (A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool) |
          searchRel φ A xy.1 xy.2 (p.run xy.1 xy.2) } ⊆ badA_ev ∪ badB_ev := by
      intro ⟨x, y⟩ hxy
      rw [Set.mem_ofPred_eq, searchRel_iff] at hxy
      rcases Finset.mem_union.mp (hallE (p.run x y)) with hiA | hiB
      · left
        intro hall
        have htrue := KClause.eval_combineAssignment_of_satOn (hall (p.run x y) hiA) y
        rw [htrue] at hxy
        exact Bool.noConfusion hxy
      · right
        intro hall
        have htrue := KClause.eval_combineAssignment_of_satOn_compl (hall (p.run x y) hiB) x
        rw [htrue] at hxy
        exact Bool.noConfusion hxy
    have hmeas : (μXY.toOuterMeasure { xy | searchRel φ A xy.1 xy.2 (p.run xy.1 xy.2) }).toReal ≤
        (μXY.toOuterMeasure badA_ev).toReal + (μXY.toOuterMeasure badB_ev).toReal := by
      have h1 := (μXY.toOuterMeasure.mono hsub).trans
        (MeasureTheory.measure_union_le (μ := μXY.toOuterMeasure) _ _)
      have h2 := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩) h1
      rwa [ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_ne_top _ _)] at h2
    have hpos_extra : 0 ≤
        (1 + 56 / (1 / 20 : ℝ)) * (max p.depth 5 : ℕ) * (2 : ℝ) ^ (-((1 / 20 : ℝ) * Δ / 4)) +
        Real.exp (-((max p.depth 5 : ℕ) : ℝ)) := by positivity
    linarith

end GoodPartitionReduction

/-! ### Main theorem (`th:main-random`, Section 1.1) -/

section MainTheorem

/-- Explicit linear communication constant `κ = expanderRadiusConst (1 / 40) / 44800` for
`th:main-random`. -/
noncomputable def mainCommConst : ℝ :=
  expanderRadiusConst (1 / 40) / 44800

/-- `mainCommConst` is strictly positive. -/
theorem mainCommConst_pos : 0 < mainCommConst := by
  unfold mainCommConst
  have := expanderRadiusConst_pos (η := 1 / 40)
  positivity

/-- Numerical fact `Real.exp (-5) < 1 / 100`. -/
theorem exp_neg_five_lt_one_hundredth : Real.exp (-5 : ℝ) < 1 / 100 := by
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 5) (by norm_num)]
  have he : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h5 : (2.7 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
    pow_lt_pow_left₀ he (by norm_num) (by norm_num)
  have hexp5 : (Real.exp 1) ^ 5 = Real.exp 5 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hexp5] at h5
  norm_num at h5 ⊢
  linarith

/-- **Main Theorem (`th:main-random`, Section 1.1 & Section 3.1)**:
Let `c ≥ 160`, `α > 0`, and `ε < 1 - exp (-5)` (in particular any `ε ≤ 99 / 100`, such as
`ε = 1 / 3`). For any clause-width sequence `c * log₂ n ≤ Δ n ≤ n` and clause-count sequence
`m n ≤ α * n * 2 ^ (Δ n)`, under a uniformly random formula `φ ~ 𝔉(m n, n, Δ n)` and an
independent uniformly random variable partition `(A, Aᶜ)` of `Fin n`, the public-coin `ε`-error
randomized communication complexity of `Search_φ` is at least `⌊mainCommConst * n⌋₊ = Ω(n)` with
probability tending to `1` as `n → ∞`. -/
theorem main_random_cnf_communication_lower_bound {c α ε : ℝ}
    (hc : 160 ≤ c) (hα : 0 < α) (hε : ε < 1 - Real.exp (-5 : ℝ))
    (Δ m : ℕ → ℕ)
    (hΔ_lo : ∀ᶠ n : ℕ in atTop, c * Real.logb 2 (n : ℝ) ≤ Δ n)
    (hΔ_hi : ∀ n, Δ n ≤ n)
    (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ α * n * (2 : ℝ) ^ (Δ n)) :
    Tendsto
      (fun n : ℕ ↦
        ((randomCNFWithPartition (m n) n (Δ n) (hΔ_hi n)).toOuterMeasure
            { p | ((Nat.floor (mainCommConst * n) : ℕ) : ℕ∞) ≤
              PublicCoin.ecomplexity ε (searchRel p.1 p.2) Set.univ Set.univ }).toReal)
      atTop (𝓝 1) := by
  classical
  set c₀ : ℝ := expanderRadiusConst (1 / 40)
  have hc₀_pos : 0 < c₀ := expanderRadiusConst_pos
  have hc₀_lt1 : c₀ < 1 := expanderRadiusConst_lt_one (by norm_num)
  have hκ_pos : 0 < mainCommConst := mainCommConst_pos
  set gap : ℝ := 1 - Real.exp (-5 : ℝ) - ε
  have hgap_pos : 0 < gap := sub_pos.mpr hε
  have hgood_whp := random_partition_isGood_whp (δ := 1 / 10) (α := α) (c := c)
    (by norm_num) le_rfl hα (by linarith) Δ m hΔ_lo hΔ_hi hm
  have hδ4 : (1 / 10 : ℝ) / 4 = 1 / 40 := by norm_num
  have hΔ_atTop : Tendsto (fun n : ℕ ↦ (Δ n : ℝ)) atTop atTop := by
    have hlog : Tendsto (fun n : ℕ ↦ c * Real.logb 2 (n : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun x : ℝ ↦ Real.log x / Real.log 2) atTop atTop :=
        Tendsto.atTop_div_const (Real.log_pos one_lt_two) Real.tendsto_log_atTop
      exact Tendsto.const_mul_atTop (by linarith) (h1.comp tendsto_natCast_atTop_atTop)
    exact tendsto_atTop_mono' atTop hΔ_lo hlog
  have hΔ_nat : Tendsto Δ atTop atTop := by
    rw [tendsto_atTop_atTop] at hΔ_atTop ⊢
    intro b
    obtain ⟨N, hN⟩ := hΔ_atTop b
    exact ⟨N, fun n hn ↦ by exact_mod_cast hN n hn⟩
  have herr1_zero : Tendsto (fun n : ℕ ↦ 2 * (2 : ℝ) ^ (-(1 / 4 : ℝ) * (Δ n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ k) atTop (𝓝 0) := by
      refine tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg zero_le_two _) ?_
      rw [Real.rpow_neg zero_le_two]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by norm_num))
    have heq : (fun n : ℕ ↦ 2 * (2 : ℝ) ^ (-(1 / 4 : ℝ) * (Δ n : ℝ))) =
        fun n : ℕ ↦ 2 * ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (Δ n) := by
      funext n; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    rw [heq]
    simpa using (h1.comp hΔ_nat).const_mul 2
  have herr2_zero : Tendsto (fun n : ℕ ↦ (1121 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1121 : ℝ)
  have herr3_zero : Tendsto (fun n : ℕ ↦ ((2 : ℝ) ^ (-(c₀ / 2))) ^ n) atTop (𝓝 0) := by
    refine tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg zero_le_two _) ?_
    rw [Real.rpow_neg zero_le_two]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two (by positivity))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hgood_whp tendsto_const_nhds ?_ ?_
  · have hev_n : ∀ᶠ n : ℕ in atTop, max (2 : ℝ) (5 / mainCommConst) ≤ n :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 2 (5 / mainCommConst))
    have hev_err1 : ∀ᶠ n : ℕ in atTop, 2 * (2 : ℝ) ^ (-(1 / 4 : ℝ) * (Δ n : ℝ)) < gap / 2 :=
      herr1_zero.eventually (gt_mem_nhds (half_pos hgap_pos))
    have hev_err2 : ∀ᶠ n : ℕ in atTop, (1121 : ℝ) / (n : ℝ) < gap / 2 :=
      herr2_zero.eventually (gt_mem_nhds (half_pos hgap_pos))
    have hev_err3 : ∀ᶠ n : ℕ in atTop, ((2 : ℝ) ^ (-(c₀ / 2))) ^ n < 1 - ε :=
      herr3_zero.eventually (gt_mem_nhds (by linarith [Real.exp_pos (-5 : ℝ)]))
    filter_upwards [hev_n, hev_err1, hev_err2, hev_err3, hΔ_lo] with n hn_big he1 he2 he3 hΔn_lo
    have hn2 : 2 ≤ n := by
      have : (2 : ℝ) ≤ n := (le_max_left _ _).trans hn_big
      exact_mod_cast this
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h5_le : (5 : ℝ) ≤ mainCommConst * n := by
      have h1 : 5 / mainCommConst ≤ n := (le_max_right _ _).trans hn_big
      rwa [div_le_iff₀ hκ_pos, mul_comm] at h1
    let μ := randomCNFWithPartition (m n) n (Δ n) (hΔ_hi n)
    by_cases hregime : (Δ n : ℝ) ≤ c₀ * n
    · have hsub : { p : KCNF (m n) n (Δ n) × Finset (Fin n) |
            IsGoodPartition p.1 p.2 (1 / 10) (1 / 4)
              (Nat.floor (expanderRadiusConst ((1 / 10 : ℝ) / 4) * n / Δ n)) } ⊆
          { p | ((Nat.floor (mainCommConst * n) : ℕ) : ℕ∞) ≤
            PublicCoin.ecomplexity ε (searchRel p.1 p.2) Set.univ Set.univ } := by
        intro ⟨φ, A⟩ hgood
        rw [Set.mem_ofPred_eq] at hgood ⊢
        rw [hδ4] at hgood
        apply le_publicCoin_ecomplexity_of_det_success_lt
          (PMF.uniformOfFintype ((A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool)))
        intro prot hprot
        have hΔpos : (0 : ℝ) < Δ n := by
          have hlog : 0 < Real.logb 2 (n : ℝ) :=
            Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < n))
          nlinarith
        set r : ℕ := Nat.floor (c₀ * n / Δ n)
        have hratio_ge1 : (1 : ℝ) ≤ c₀ * n / Δ n := (one_le_div hΔpos).mpr hregime
        have hr_ge : (c₀ * n / Δ n) / 2 ≤ r := by
          have h1 : c₀ * n / Δ n < (r : ℝ) + 1 := Nat.lt_floor_add_one _
          have hr1 : (1 : ℝ) ≤ r := by
            have : 1 ≤ r := Nat.le_floor (by simpa using hratio_ge1)
            exact_mod_cast this
          linarith
        have hrΔ_ge : (c₀ / 2) * n ≤ (r : ℝ) * Δ n := by
          have h1 := mul_le_mul_of_nonneg_right hr_ge hΔpos.le
          have h2 : (c₀ * n / Δ n) / 2 * Δ n = (c₀ / 2) * n := by field_simp [hΔpos.ne']
          linarith
        have hmax_le_κn : ((max prot.depth 5 : ℕ) : ℝ) ≤ mainCommConst * n := by
          have hp_le : (prot.depth : ℝ) ≤ mainCommConst * n := by
            have : prot.depth ≤ Nat.floor (mainCommConst * n) := le_of_lt hprot
            exact (Nat.cast_le.mpr this).trans (Nat.floor_le (by positivity))
          rw [Nat.cast_max, Nat.cast_ofNat]
          exact max_le hp_le h5_le
        have hd_ok : ((max prot.depth 5 : ℕ) : ℝ) ≤ ((1 / 20 : ℝ) ^ 2 / 56) * r * Δ n := by
          have hcoef : mainCommConst = ((1 / 20 : ℝ) ^ 2 / 56) * (c₀ / 2) := by
            unfold mainCommConst
            dsimp only [c₀]
            ring
          calc ((max prot.depth 5 : ℕ) : ℝ)
              ≤ mainCommConst * n := hmax_le_κn
            _ = ((1 / 20 : ℝ) ^ 2 / 56) * ((c₀ / 2) * n) := by rw [hcoef]; ring
            _ ≤ ((1 / 20 : ℝ) ^ 2 / 56) * ((r : ℝ) * Δ n) :=
                mul_le_mul_of_nonneg_left hrΔ_ge (by positivity)
            _ = ((1 / 20 : ℝ) ^ 2 / 56) * r * Δ n := by ring
        have hsucc := good_partition_protocol_success_le φ A hgood prot hd_ok
        have h2pow_le : (2 : ℝ) ^ (-((1 / 20 : ℝ) * Δ n / 4)) ≤ 1 / ((n : ℝ) ^ 2) := by
          have hlo : 160 * Real.logb 2 (n : ℝ) ≤ Δ n := by
            have hlog_nn : 0 ≤ Real.logb 2 (n : ℝ) :=
              Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
            exact (mul_le_mul_of_nonneg_right hc hlog_nn).trans hΔn_lo
          have hexp_le : -((1 / 20 : ℝ) * Δ n / 4) ≤ -(2 * Real.logb 2 (n : ℝ)) := by linarith
          calc (2 : ℝ) ^ (-((1 / 20 : ℝ) * Δ n / 4))
              ≤ (2 : ℝ) ^ (-(2 * Real.logb 2 (n : ℝ))) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
            _ = ((2 : ℝ) ^ (2 * Real.logb 2 (n : ℝ)))⁻¹ := Real.rpow_neg zero_le_two _
            _ = (((2 : ℝ) ^ Real.logb 2 (n : ℝ)) ^ (2 : ℕ))⁻¹ := by
                rw [mul_comm, Real.rpow_mul zero_le_two, Real.rpow_two]
            _ = 1 / ((n : ℝ) ^ 2) := by
                rw [Real.rpow_logb two_pos one_lt_two.ne' hn_pos, one_div]
        have hmid_le : (1 + 56 / (1 / 20 : ℝ)) * (max prot.depth 5 : ℕ) *
            (2 : ℝ) ^ (-((1 / 20 : ℝ) * Δ n / 4)) ≤ 1121 / (n : ℝ) := by
          have h1121 : (1 + 56 / (1 / 20 : ℝ)) = 1121 := by norm_num
          have hmax_le_n : ((max prot.depth 5 : ℕ) : ℝ) ≤ n := by
            have hκ_le1 : mainCommConst ≤ 1 := by
              unfold mainCommConst; linarith
            nlinarith
          rw [h1121]
          calc 1121 * ((max prot.depth 5 : ℕ) : ℝ) * (2 : ℝ) ^ (-((1 / 20 : ℝ) * Δ n / 4))
              ≤ 1121 * (n : ℝ) * (1 / ((n : ℝ) ^ 2)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hmax_le_n (by norm_num)) h2pow_le
                  (Real.rpow_nonneg zero_le_two _) (by positivity)
            _ = 1121 / (n : ℝ) := by field_simp [hn_pos.ne']
        have hexp_le : Real.exp (-((max prot.depth 5 : ℕ) : ℝ)) ≤ Real.exp (-5 : ℝ) := by
          apply Real.exp_le_exp.mpr
          have h5 : (5 : ℝ) ≤ (max prot.depth 5 : ℕ) := by exact_mod_cast le_max_right prot.depth 5
          linarith
        linarith
      exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
    · push Not at hregime
      have hall : { p : KCNF (m n) n (Δ n) × Finset (Fin n) |
            ((Nat.floor (mainCommConst * n) : ℕ) : ℕ∞) ≤
              PublicCoin.ecomplexity ε (searchRel p.1 p.2) Set.univ Set.univ } = Set.univ := by
        ext ⟨φ, A⟩
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        apply le_publicCoin_ecomplexity_of_det_success_lt
          (PMF.uniformOfFintype ((A → Bool) × ((Aᶜ : Finset (Fin n)) → Bool)))
        intro prot hprot
        have hsucc := large_width_protocol_success_le φ A prot
        have hd_le : (prot.depth : ℝ) ≤ (c₀ / 2) * n := by
          have h1 : (prot.depth : ℝ) ≤ mainCommConst * n :=
            (Nat.cast_le.mpr (le_of_lt hprot)).trans (Nat.floor_le (by positivity))
          have h2 : mainCommConst ≤ c₀ / 2 := by
            unfold mainCommConst; dsimp only [c₀]; linarith
          nlinarith
        have hpow_le : (2 : ℝ) ^ prot.depth * (2 : ℝ) ^ (-(Δ n : ℝ)) ≤
            ((2 : ℝ) ^ (-(c₀ / 2))) ^ n := by
          rw [← Real.rpow_natCast (2 : ℝ) prot.depth, ← Real.rpow_add two_pos,
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(c₀ / 2))) n, ← Real.rpow_mul zero_le_two]
          apply Real.rpow_le_rpow_of_exponent_le one_le_two
          linarith
        exact hsucc.trans_lt (hpow_le.trans_lt he3)
      have hu1 : (μ.toOuterMeasure Set.univ).toReal = 1 := by
        simpa using PMF.toOuterMeasure_toReal_add_compl μ Set.univ
      rw [hall, hu1]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact PMF.toOuterMeasure_le_one _ _)
  · refine Eventually.of_forall fun n ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact PMF.toOuterMeasure_le_one _ _)

/-- **Corollary of `th:main-random` for private-coin randomized communication complexity**:
immediate from `PublicCoin.ecomplexity_le_privateCoin`. -/
theorem main_random_cnf_privateCoin_lower_bound {c α ε : ℝ}
    (hc : 160 ≤ c) (hα : 0 < α) (hε : ε < 1 - Real.exp (-5 : ℝ))
    (Δ m : ℕ → ℕ)
    (hΔ_lo : ∀ᶠ n : ℕ in atTop, c * Real.logb 2 (n : ℝ) ≤ Δ n)
    (hΔ_hi : ∀ n, Δ n ≤ n)
    (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ α * n * (2 : ℝ) ^ (Δ n)) :
    Tendsto
      (fun n : ℕ ↦
        ((randomCNFWithPartition (m n) n (Δ n) (hΔ_hi n)).toOuterMeasure
            { p | ((Nat.floor (mainCommConst * n) : ℕ) : ℕ∞) ≤
              PrivateCoin.ecomplexity ε (searchRel p.1 p.2) Set.univ Set.univ }).toReal)
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (main_random_cnf_communication_lower_bound hc hα hε Δ m hΔ_lo hΔ_hi hm)
    tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun n ↦ ?_
    refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono ?_)
    intro p hp
    exact le_trans hp PublicCoin.ecomplexity_le_privateCoin
  · refine Eventually.of_forall fun n ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact PMF.toOuterMeasure_le_one _ _)

/-- **Corollary of `th:main-random` for deterministic communication complexity**:
immediate from `PublicCoin.ecomplexity_le_protocol` at `ε = 1 / 3`. -/
theorem main_random_cnf_det_lower_bound {c α : ℝ}
    (hc : 160 ≤ c) (hα : 0 < α) (Δ m : ℕ → ℕ)
    (hΔ_lo : ∀ᶠ n : ℕ in atTop, c * Real.logb 2 (n : ℝ) ≤ Δ n)
    (hΔ_hi : ∀ n, Δ n ≤ n)
    (hm : ∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ α * n * (2 : ℝ) ^ (Δ n)) :
    Tendsto
      (fun n : ℕ ↦
        ((randomCNFWithPartition (m n) n (Δ n) (hΔ_hi n)).toOuterMeasure
            { p | ((Nat.floor (mainCommConst * n) : ℕ) : ℕ∞) ≤
              Protocol.ecomplexity (searchRel p.1 p.2) Set.univ Set.univ }).toReal)
      atTop (𝓝 1) := by
  have hε : (1 / 3 : ℝ) < 1 - Real.exp (-5 : ℝ) := by
    linarith [exp_neg_five_lt_one_hundredth]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (main_random_cnf_communication_lower_bound hc hα hε Δ m hΔ_lo hΔ_hi hm)
    tendsto_const_nhds ?_ ?_
  · refine Eventually.of_forall fun n ↦ ?_
    refine ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono ?_)
    intro p hp
    exact le_trans hp (PublicCoin.ecomplexity_le_protocol (by norm_num))
  · refine Eventually.of_forall fun n ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact PMF.toOuterMeasure_le_one _ _)

end MainTheorem

/-! ### Concrete non-degenerate joint-hypothesis non-vacuity witnesses -/

section NonVacuity

/-- Concrete non-degenerate `(2, 2, 2)`-expander bipartite CNF on `n = 4` variables and `m = 2`
clauses (disjoint neighborhoods `{0, 1}` and `{2, 3}`), witnessing joint satisfiability of all
hypotheses of `bipartite_cnf_communication_bound` on non-trivial `n ≥ 4, m ≥ 2, Δ ≥ 2, r ≥ 2`. -/
theorem bipartite_cnf_nonvacuity_witness :
    ∃ (φ : BipartiteCNF 2 4) (p : Protocol (BitString 4) (BitString 4) (Fin 2)),
      φ.G₁.IsExpander 2 2 1 ∧ φ.G₂.IsExpander 2 2 1 ∧
      (p.depth : ℝ) ≤ ((min (1 : ℝ) 1) ^ 2 / 56) * 2 * 2 := by
  let G : BipartiteGraph (Fin 2) (Fin 4) :=
    ⟨fun i ↦ if i = 0 then {0, 1} else {2, 3}⟩
  have hG : G.IsExpander 2 2 1 := by
    rw [BipartiteGraph.isExpander_iff]
    refine ⟨fun i ↦ ?_, fun S _ ↦ ?_⟩
    · fin_cases i <;> decide
    · have hcases : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
        by_cases h0m : (0 : Fin 2) ∈ S <;> by_cases h1m : (1 : Fin 2) ∈ S
        · right; right; right; ext x; fin_cases x <;> simp [h0m, h1m]
        · right; left; ext x; fin_cases x <;> simp [h0m, h1m]
        · right; right; left; ext x; fin_cases x <;> simp [h0m, h1m]
        · left; ext x; fin_cases x <;> simp [h0m, h1m]
      rcases hcases with rfl | rfl | rfl | rfl
      · simp
      · have : (G.neighborsSet {0}).card = 2 := by
          rw [BipartiteGraph.neighborsSet_singleton]; decide
        rw [this]
        norm_num
      · have : (G.neighborsSet {1}).card = 2 := by
          rw [BipartiteGraph.neighborsSet_singleton]; decide
        rw [this]
        norm_num
      · have : (G.neighborsSet ({0, 1} : Finset (Fin 2))).card = 4 := by
          have hunion : ({0, 1} : Finset (Fin 2)) = {0} ∪ {1} := by decide
          rw [hunion, BipartiteGraph.neighborsSet_union, BipartiteGraph.neighborsSet_singleton,
            BipartiteGraph.neighborsSet_singleton]
          decide
        have hc : ({0, 1} : Finset (Fin 2)).card = 2 := by decide
        rw [this, hc]
        norm_num
  refine ⟨⟨G, G, fun _ _ ↦ true, fun _ _ ↦ false⟩, Protocol.output 0, hG, hG, ?_⟩
  simp only [Protocol.depth_output, Nat.cast_zero, min_self]
  norm_num

/-- Concrete non-degenerate sequences `(Δ, m)` satisfying all hypotheses of
`main_random_cnf_communication_lower_bound`, `random_partition_isGood_whp`, and
`random_bipartite_graph_expander_whp` simultaneously (with `c = 160`, `α = 2`, `ε = 1 / 3`,
and `Δ n = min n ⌈160 log₂ n⌉₊`, `m n = n * 2 ^ (Δ n)`). -/
theorem main_random_cnf_nonvacuity_witness :
    ∃ (Δ m : ℕ → ℕ),
      (∀ᶠ n : ℕ in atTop, (160 : ℝ) * Real.logb 2 (n : ℝ) ≤ Δ n) ∧
      (∀ n, Δ n ≤ n) ∧
      (∀ᶠ n : ℕ in atTop, (m n : ℝ) ≤ 2 * n * (2 : ℝ) ^ (Δ n)) ∧
      (∀ᶠ n : ℕ in atTop, Real.log 2 * (2 : ℝ) ^ (Δ n) * n ≤ m n) := by
  let Δ : ℕ → ℕ := fun n ↦ min n (Nat.ceil ((160 : ℝ) * Real.logb 2 (n : ℝ)))
  let m : ℕ → ℕ := fun n ↦ n * 2 ^ (Δ n)
  refine ⟨Δ, m, ?_, fun n ↦ min_le_left _ _, ?_, ?_⟩
  · refine eventually_atTop.mpr ⟨1000000, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hsqrt_ge : (1000 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h1 : (1000 : ℝ) ^ 2 ≤ (n : ℝ) := by
        have : (1000000 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)] using Real.sqrt_le_sqrt h1
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn_pos.le
      have h1 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        rw [← hsq, Real.log_pow]; norm_num
      have h2 := Real.log_le_sub_one_of_pos hsqrt_pos
      linarith
    have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogb_le : (160 : ℝ) * Real.logb 2 (n : ℝ) ≤ 640 * Real.sqrt (n : ℝ) := by
      rw [Real.logb]
      have h1 : Real.log (n : ℝ) / Real.log 2 ≤ Real.log (n : ℝ) / (1 / 2) :=
        div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n)))
          (by norm_num) hlog2.le
      linarith
    have hceil_le : Nat.ceil ((160 : ℝ) * Real.logb 2 (n : ℝ)) ≤ n := by
      rw [Nat.ceil_le]
      have hsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt hn_pos.le
      nlinarith
    have hΔ_eq : Δ n = Nat.ceil ((160 : ℝ) * Real.logb 2 (n : ℝ)) := min_eq_right hceil_le
    rw [hΔ_eq]
    exact Nat.le_ceil _
  · refine Eventually.of_forall fun n ↦ ?_
    dsimp only [m]
    push_cast
    nlinarith [pow_nonneg (zero_le_two (α := ℝ)) (Δ n)]
  · refine Eventually.of_forall fun n ↦ ?_
    dsimp only [m]
    push_cast
    have hlog2 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ (Δ n) * n := by positivity
    nlinarith

end NonVacuity

end Papers.arxiv_2507_12124
