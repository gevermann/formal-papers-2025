module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepu Benson, Balagopal Komarath, Nikhil
   Mande, Sai Soumya Nalli, Jayalal Sarma, Karteek Sreenivasaiah, "Sensitivity and Query
   Complexity under Uncertainty", arXiv:2507.00148, https://arxiv.org/abs/2507.00148. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00148.Sensitivity
public import Papers.arxiv_2507_00148.QuantumSim
public import CslibFrontier.Computability.QueryComplexity.Quantum.ValueAdversary
import CslibFrontier.Computability.DecisionTree.Composition
import CslibFrontier.Computability.QueryComplexity.Randomized
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relationships Between Deterministic, Randomized, and Quantum `u`-Query Complexity

This module formalizes Section 4.1, Section 4.3, and Definition 1.4 (`mMUX_n`) of
*Sensitivity and Query Complexity under Uncertainty* (`arXiv:2507.00148`):

- Lemma 4.1 (`lem_yao`): Yao's minimax principle for ternary decision trees.
- Theorem 4.2 (`thm_ambainis`): Ambainis's adversary lower bound for `u`-query quantum algorithms.
- Lemma 4.3 (`lem_unstable_randomized_quantum_bs`): `bs_u(f) ≤ 10 * R_u(f)` and
  `bs_u(f) ≤ 1225 * Q_u(f)^2`.
- Theorem 4.4 / Theorem 1.4 (`thm_hazard_free_relationships`):
  `D_u(f) ≤ 200 * R_u(f)^2` and `D_u(f) ≤ 3001250 * Q_u(f)^4`.
- Lemma 1.3 (`lem_monsame`): for monotone `f`, `D(f) ≤ D_u(f) ≤ 2 * D(f)`,
  `R(f) ≤ R_u(f) ≤ 64 * R(f)`, and `Q(f) ≤ 2 * Q_u(f)`, `Q_u(f) ≤ 192 * Q(f)`.
- Definition 1.4 (`mMuxFun_isMonotone`, `mMuxFun_depth_eq`): monotonicity and
  `D(mMUX_n) = n + 1` (hence `D_u(mMUX_n) ≤ 2 * (n + 1)`).
-/

public section

namespace Papers.arxiv_2507_00148

open Finset Convexity
open scoped NNReal ENNReal

/-! ## Section 4.1: Yao's Minimax Principle, Ambainis's Bound, and Query Relationships -/

/-- **Lemma 4.1 (`lem: yao`) of `arXiv:2507.00148`**:
Yao's minimax principle for ternary decision trees: `k ≤ R_{u, ε}(f)` iff there exists an input
distribution `μ` on `K3String n` with `k ≤ D_{u, ε, μ}(f)`. -/
theorem lem_yao {n : ℕ} (f : Cslib.BooleanFunction n) (ε : ℝ≥0) (k : ℕ) :
    k ≤ uRandomizedComplexityEps ε f ↔
      ∃ μ : StdSimplex ℝ (K3String n), k ≤ uDistributionalComplexityEps ε μ f := by
  have hex : ∃ t : TernaryTree (Fin n) K3, ∀ x, t.eval x = hazardFreeExt f x :=
    let ⟨t, ht, _⟩ := TernaryTree.exists_computes (hazardFreeExt f); ⟨t, ht⟩
  let C := ternaryTreeRandomizedCost (Fin n) K3
  obtain ⟨μ₀, hμ₀⟩ := C.exists_simplexDistributionalComplexity_eq_simplexComplexity
    (ε := ε) (R := fun x z => z = hazardFreeExt f x) hex
  constructor
  · intro hk
    refine ⟨μ₀, ?_⟩
    rw [uDistributionalComplexityEps_eq, hμ₀]
    exact hk
  · rintro ⟨μ, hμ⟩
    exact hμ.trans
      ((ternaryTreeRandomizedCost (Fin n) K3).simplexDistributionalComplexity_le_simplexComplexity
        μ hex)

/-- **Theorem 4.2 (`thm: ambainis`, [Amb02, Theorem 5.1])**:
Ambainis's quantum adversary lower bound specialized to the `u`-query model on `K3String n`. -/
theorem thm_ambainis {n : ℕ} (f : Cslib.BooleanFunction n)
    {R : Finset (K3String n × K3String n)} (hR : R.Nonempty)
    (hne : ∀ p ∈ R, hazardFreeExt f p.1 ≠ hazardFreeExt f p.2)
    {m m' l l' : ℕ}
    (hm : ∀ p ∈ R, m ≤ (R.filter fun q => q.1 = p.1).card)
    (hm' : ∀ p ∈ R, m' ≤ (R.filter fun q => q.2 = p.2).card)
    (hl : ∀ p ∈ R, ∀ i : Fin n, (R.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = p.1).card ≤ l)
    (hl' : ∀ p ∈ R, ∀ i : Fin n, (R.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = p.2).card ≤ l')
    {T : ℕ} (hT : ComputesUQuantum f T) :
    (1 - 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3))) * Real.sqrt ((m : ℝ) * m') ≤
      2 * (T : ℝ) * Real.sqrt ((l * l' : ℕ) : ℝ) := by
  classical
  obtain ⟨W, _, U, ψ₀, out, hψ₀, hsucc⟩ := hT
  let enc : K3String n → (Fin n → ZMod 3) := fun x i => k3EquivZMod3 (x i)
  let Rz : Finset ((Fin n → ZMod 3) × (Fin n → ZMod 3)) :=
    R.image fun p => (enc p.1, enc p.2)
  have henc_inj : Function.Injective enc := fun x y h =>
    funext fun i => k3EquivZMod3.injective (congrFun h i)
  have hpair_inj : Function.Injective (fun p : K3String n × K3String n => (enc p.1, enc p.2)) :=
    fun p q h => Prod.ext (henc_inj (congrArg Prod.fst h)) (henc_inj (congrArg Prod.snd h))
  let fz : (Fin n → ZMod 3) → K3 := fun z => hazardFreeExt f (fun i => k3EquivZMod3.symm (z i))
  have hfz : ∀ x : K3String n, fz (enc x) = hazardFreeExt f x := fun x => by
    simp [fz, enc]
  have hRz_ne : Rz.Nonempty := hR.image _
  have hRz_hne : ∀ p ∈ Rz, fz p.1 ≠ fz p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    rw [hfz, hfz]; exact hne q hq
  have h1 : ∀ p ∈ Rz, (1 - 1 / 3 : ℝ) ≤ Cslib.Quantum.measureProb
      (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) U ψ₀ p.1 T)
      (Finset.univ.filter fun q => out q = fz p.1) := by
    intro p hp
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
    rw [hfz]; norm_num; exact hsucc q.1
  have h2 : ∀ p ∈ Rz, (1 - 1 / 3 : ℝ) ≤ Cslib.Quantum.measureProb
      (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) U ψ₀ p.2 T)
      (Finset.univ.filter fun q => out q = fz p.2) := by
    intro p hp
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp
    rw [hfz]; norm_num; exact hsucc q.2
  have hcard_eq : ∀ (P : K3String n × K3String n → Prop) [DecidablePred P]
      (Pz : (Fin n → ZMod 3) × (Fin n → ZMod 3) → Prop) [DecidablePred Pz],
      (∀ q, Pz (enc q.1, enc q.2) ↔ P q) →
      (Rz.filter Pz).card = (R.filter P).card := by
    intro P _ Pz _ hiff
    rw [Finset.filter_image]
    have : (R.filter fun q => Pz (enc q.1, enc q.2)) = R.filter P := by
      ext q; simp [hiff]
    rw [Finset.card_image_of_injective _ hpair_inj, this]
  have hRz_m : ∀ p ∈ Rz, m ≤ (Rz.filter fun q => q.1 = p.1).card := by
    intro p hp
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
    rw [hcard_eq (fun q => q.1 = p₀.1) _ (fun q => henc_inj.eq_iff)]
    exact hm p₀ hp₀
  have hRz_m' : ∀ p ∈ Rz, m' ≤ (Rz.filter fun q => q.2 = p.2).card := by
    intro p hp
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
    rw [hcard_eq (fun q => q.2 = p₀.2) _ (fun q => henc_inj.eq_iff)]
    exact hm' p₀ hp₀
  have hRz_L : ∀ p ∈ Rz, ∀ i : Fin n, p.1 i ≠ p.2 i →
      (Rz.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = p.1).card *
        (Rz.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = p.2).card ≤ l * l' := by
    intro p hp i _
    obtain ⟨p₀, hp₀, rfl⟩ := Finset.mem_image.mp hp
    rw [hcard_eq (fun q => q.1 i ≠ q.2 i ∧ q.1 = p₀.1) _
        (fun q => by simp [enc, k3EquivZMod3.injective.eq_iff, henc_inj.eq_iff]),
      hcard_eq (fun q => q.1 i ≠ q.2 i ∧ q.2 = p₀.2) _
        (fun q => by simp [enc, k3EquivZMod3.injective.eq_iff, henc_inj.eq_iff])]
    exact Nat.mul_le_mul (hl p₀ hp₀ i) (hl' p₀ hp₀ i)
  exact Cslib.Quantum.one_sub_two_mul_sqrt_mul_sqrt_le_two_mul_mul_sqrt_value
    (Cslib.Quantum.addStep (V := ZMod 3)) U hψ₀ T out fz hRz_ne hRz_hne h1 h2
    (by norm_num) hRz_m hRz_m' hRz_L

/-- **Lemma 4.3 (`lem: unstable randomized quantum bs`) of `arXiv:2507.00148`**:
`bs_u(f) ≤ 10 * R_u(f)` and `bs_u(f) ≤ 1225 * Q_u(f)^2`. -/
theorem lem_unstable_randomized_quantum_bs {n : ℕ} (f : Cslib.BooleanFunction n) :
    uBlockSensitivity f ≤ 10 * uRandomizedComplexity f ∧
      uBlockSensitivity f ≤ 1225 * (uQuantumComplexity f) ^ 2 := by
  classical
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (K3String n))
    Finset.univ_nonempty (uBlockSensitivityAt f)
  obtain ⟨F, hF, hFcard⟩ := Finset.exists_mem_eq_sup
    (Finset.univ.filter (IsUSensitiveFamily f x))
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [isUSensitiveFamily_iff]⟩⟩
    Finset.card
  have hF' := (Finset.mem_filter.mp hF).2
  set k := F.card
  have hk_eq : uBlockSensitivity f = k := by
    rw [uBlockSensitivity_eq_sup, hx, uBlockSensitivityAt_eq_sup, hFcard]
  rw [hk_eq]
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · rw [hk0]; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  have hchoose : ∀ B ∈ F, ∃ y : K3String n,
      (∀ j, y j ≠ x j ↔ j ∈ B) ∧ hazardFreeExt f y ≠ hazardFreeExt f x := fun B hB => hF'.1 B hB
  let xB (B : Cslib.QueryComplexity.Block n) : K3String n :=
    if h : B ∈ F then (hchoose B h).choose else x
  have hxB_diff : ∀ B ∈ F, ∀ j, xB B j ≠ x j ↔ j ∈ B := fun B hB => by
    simp only [xB, hB, ↓reduceDIte]; exact (hchoose B hB).choose_spec.1
  have hxB_ne : ∀ B ∈ F, hazardFreeExt f (xB B) ≠ hazardFreeExt f x := fun B hB => by
    simp only [xB, hB, ↓reduceDIte]; exact (hchoose B hB).choose_spec.2
  have hxB_ne_x : ∀ B ∈ F, xB B ≠ x := fun B hB h => hxB_ne B hB (by rw [h])
  have hxB_inj : Set.InjOn xB (F : Set (Cslib.QueryComplexity.Block n)) := by
    intro B1 hB1 B2 hB2 heq
    ext j
    rw [← hxB_diff B1 hB1 j, ← hxB_diff B2 hB2 j, heq]
  have hB_nonempty : ∀ B ∈ F, B.Nonempty := fun B hB => by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (hxB_ne_x B hB)
    exact ⟨j, (hxB_diff B hB j).mp hj⟩
  constructor
  · -- Part 1: Randomized lower bound `k ≤ 10 * R_u(f)` via Yao's principle.
    let w : K3String n → ℝ := fun z =>
      if z = x then 1 / 2
      else if z ∈ F.image xB then 1 / (2 * (k : ℝ))
      else 0
    have hw_nonneg : ∀ z, 0 ≤ w z := fun z => by
      dsimp only [w]; split_ifs <;> positivity
    have hx_not_img : x ∉ F.image xB := by
      intro hmem
      obtain ⟨B, hB, hBx⟩ := Finset.mem_image.mp hmem
      exact hxB_ne_x B hB hBx
    have hsum_w : ∑ z : K3String n, w z = 1 := by
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
      have hsplit : ∑ z : K3String n, w z = w x + ∑ z ∈ F.image xB, w z := by
        rw [← Finset.sum_insert hx_not_img]
        refine (Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_).symm
        rw [Finset.mem_insert, not_or] at hz
        simp only [w, hz.1, hz.2, ↓reduceIte]
      rw [hsplit]
      have hwx : w x = 1 / 2 := by simp [w]
      have hwimg : ∑ z ∈ F.image xB, w z = 1 / 2 := by
        have hterm : ∀ z ∈ F.image xB, w z = 1 / (2 * (k : ℝ)) := fun z hz => by
          have hzx : z ≠ x := fun h => hx_not_img (h ▸ hz)
          simp only [w, hzx, hz, ↓reduceIte]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_image_of_injOn hxB_inj,
          nsmul_eq_mul]
        change (k : ℝ) * (1 / (2 * (k : ℝ))) = 1 / 2
        field_simp [hk_ne]
      linarith
    let μ : StdSimplex ℝ (K3String n) :=
      ⟨Finsupp.equivFunOnFinite.symm w, fun z => hw_nonneg z, by
        simpa [Finsupp.sum_fintype] using hsum_w⟩
    have hdist : ∀ t : TernaryTree (Fin n) K3,
        μ.errorProb (fun z => t.eval z = hazardFreeExt f z) ≤ (1 / 3 : ℝ≥0) →
        k ≤ 10 * t.depth := by
      intro t herr
      have herr' : ∑ z : K3String n, w z * (if t.eval z = hazardFreeExt f z then (0 : ℝ) else 1) ≤
          1 / 3 := by
        have h := StdSimplex.errorProb_eq_sum (fun z => t.eval z = hazardFreeExt f z) μ
        rw [h, Finsupp.sum_fintype] at herr
        · simpa [μ] using herr
        · intro _; simp
      by_contra hlt
      push Not at hlt
      have hdepth_lt : (t.depth : ℝ) < (k : ℝ) / 10 := by
        have : (10 * t.depth : ℝ) < (k : ℝ) := by exact_mod_cast hlt
        linarith
      by_cases htx : t.eval x = hazardFreeExt f x
      · let Fmiss := F.filter fun B => Disjoint B (t.queries x)
        let Fhit := F.filter fun B => ¬ Disjoint B (t.queries x)
        have hhit_le : Fhit.card ≤ t.depth := by
          refine (Finset.card_le_card_biUnion (f := fun B => B ∩ t.queries x)
            (fun B1 h1 B2 h2 hne => Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left
              (hF'.2 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne))
            (fun B hB => Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hB).2 |> fun ⟨j, hj1,
              hj2⟩ =>
              ⟨j, Finset.mem_inter.mpr ⟨hj1, hj2⟩⟩)).trans ?_
          exact (Finset.card_le_card
            (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)).trans
            (t.card_queries_le_depth x)
        have hsp := Finset.card_filter_add_card_filter_not (s :=
          F) (fun B => Disjoint B (t.queries x))
        have hsp' : Fmiss.card + Fhit.card = k := hsp
        have hmiss_ge : (k : ℝ) - t.depth ≤ Fmiss.card := by
          have : k ≤ Fmiss.card + t.depth := by omega
          have h' : (k : ℝ) ≤ (Fmiss.card : ℝ) + (t.depth : ℝ) := by exact_mod_cast this
          linarith
        have hsum_err : ∑ z ∈ Fmiss.image xB,
            w z * (if t.eval z = hazardFreeExt f z then (0 : ℝ) else 1) ≤ 1 / 3 := by
          refine (Finset.sum_le_univ_sum_of_nonneg fun z => ?_).trans herr'
          have := hw_nonneg z; split_ifs <;> positivity
        have hmiss_eq : ∑ z ∈ Fmiss.image xB,
            w z * (if t.eval z = hazardFreeExt f z then (0 : ℝ) else 1) =
            (Fmiss.card : ℝ) * (1 / (2 * (k : ℝ))) := by
          have hterm : ∀ z ∈ Fmiss.image xB,
              w z * (if t.eval z = hazardFreeExt f z then (0 : ℝ) else 1) = 1 / (2 * (k : ℝ)) := by
            intro z hz
            obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hz
            have hBF : B ∈ F := (Finset.mem_filter.mp hB).1
            have hdisj : Disjoint B (t.queries x) := (Finset.mem_filter.mp hB).2
            have heval : t.eval (xB B) = t.eval x := t.eval_eq_of_forall_mem_queries fun j hj => by
              by_contra hne
              exact Finset.disjoint_right.mp hdisj hj ((hxB_diff B hBF j).mp hne)
            have hne_f : t.eval (xB B) ≠ hazardFreeExt f (xB B) := by
              rw [heval, htx]; exact (hxB_ne B hBF).symm
            have hmem_img : xB B ∈ F.image xB := Finset.mem_image_of_mem xB hBF
            have hne_x : xB B ≠ x := hxB_ne_x B hBF
            simp only [w, hne_x, hmem_img, hne_f, ↓reduceIte, mul_one]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const,
            Finset.card_image_of_injOn (hxB_inj.mono (Finset.filter_subset _ _)), nsmul_eq_mul]
        rw [hmiss_eq] at hsum_err
        have hk_pos_r : (0 : ℝ) < k := Nat.cast_pos.mpr hkpos
        have hbound : (9 / 20 : ℝ) < (Fmiss.card : ℝ) * (1 / (2 * (k : ℝ))) := by
          have h1 : (9 / 10 : ℝ) * k < Fmiss.card := by linarith
          calc (9 / 20 : ℝ) = ((9 / 10 : ℝ) * k) * (1 / (2 * (k : ℝ))) := by
                field_simp [hk_pos_r.ne']; ring
            _ < (Fmiss.card : ℝ) * (1 / (2 * (k : ℝ))) := by gcongr
        linarith
      · have hsingle : w x * (if t.eval x = hazardFreeExt f x then (0 : ℝ) else 1) ≤ 1 / 3 :=
          (Finset.single_le_sum (fun z _ => by have := hw_nonneg z; split_ifs <;> positivity)
            (Finset.mem_univ x)).trans herr'
        simp [w, htx] at hsingle
        linarith
    have hhex : ∃ t : TernaryTree (Fin n) K3, ∀ z, t.eval z = hazardFreeExt f z :=
      let ⟨t, ht, _⟩ := TernaryTree.exists_computes (hazardFreeExt f); ⟨t, ht⟩
    obtain ⟨t, ht, htd⟩ :=
      (ternaryTreeRandomizedCost (Fin n) K3).exists_simplexDistributionalComplexity_eq
      (ε := 1 / 3) (R := fun z v => v = hazardFreeExt f z) μ hhex
    have hle_dist : k ≤ 10 * uDistributionalComplexityEps (1 / 3) μ f := by
      rw [uDistributionalComplexityEps_eq, ← htd]
      exact hdist t ht
    have hdist_le : uDistributionalComplexityEps (1 / 3) μ f ≤ uRandomizedComplexity f :=
      (ternaryTreeRandomizedCost (Fin n) K3).simplexDistributionalComplexity_le_simplexComplexity
        μ hhex
    exact hle_dist.trans (Nat.mul_le_mul_left 10 hdist_le)
  · -- Part 2: Quantum lower bound `k ≤ 1225 * Q_u(f)^2` via Ambainis's theorem.
    have hn_pos : 0 < n := by
      obtain ⟨B, hB⟩ := Finset.card_pos.mp hkpos
      obtain ⟨j, _⟩ := hB_nonempty B hB
      exact Fin.pos j
    have hexQ : {T | ComputesUQuantum f T}.Nonempty := ⟨n, computesUQuantum_self hn_pos f⟩
    set T := uQuantumComplexity f
    have hT : ComputesUQuantum f T := Nat.sInf_mem hexQ
    let R : Finset (K3String n × K3String n) := F.image fun B => (x, xB B)
    have hRne : R.Nonempty := (Finset.card_pos.mp hkpos).image _
    have hR_hne : ∀ p ∈ R, hazardFreeExt f p.1 ≠ hazardFreeExt f p.2 := by
      intro p hp
      obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hp
      exact (hxB_ne B hB).symm
    have hRm : ∀ p ∈ R, k ≤ (R.filter fun q => q.1 = p.1).card := by
      intro p hp
      obtain ⟨B, -, rfl⟩ := Finset.mem_image.mp hp
      have hfilt : R.filter (fun q => q.1 = x) = R := Finset.filter_true_of_mem fun q hq => by
        obtain ⟨B', -, rfl⟩ := Finset.mem_image.mp hq; rfl
      rw [hfilt, Finset.card_image_of_injOn
        (fun B1 h1 B2 h2 h => hxB_inj h1 h2 (congrArg Prod.snd h))]
    have hRm' : ∀ p ∈ R, 1 ≤ (R.filter fun q => q.2 = p.2).card := fun p hp =>
      Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have hRl : ∀ p ∈ R, ∀ i : Fin n, (R.filter fun q => q.1 i ≠ q.2 i ∧ q.1 = p.1).card ≤ 1 := by
      intro p hp i
      refine Finset.card_le_one.mpr fun q1 hq1 q2 hq2 => ?_
      have ⟨hq1R, hq1i, _⟩ := Finset.mem_filter.mp hq1
      have ⟨hq2R, hq2i, _⟩ := Finset.mem_filter.mp hq2
      obtain ⟨B1, hB1, rfl⟩ := Finset.mem_image.mp hq1R
      obtain ⟨B2, hB2, rfl⟩ := Finset.mem_image.mp hq2R
      have hi1 : i ∈ B1 := (hxB_diff B1 hB1 i).mp hq1i.symm
      have hi2 : i ∈ B2 := (hxB_diff B2 hB2 i).mp hq2i.symm
      have hB12 : B1 = B2 := by
        by_contra hne
        exact Finset.disjoint_left.mp (hF'.2 hB1 hB2 hne) hi1 hi2
      rw [hB12]
    have hRl' : ∀ p ∈ R, ∀ i : Fin n, (R.filter fun q => q.1 i ≠ q.2 i ∧ q.2 = p.2).card ≤ 1 := by
      intro p hp i
      refine Finset.card_le_one.mpr fun q1 hq1 q2 hq2 => ?_
      have ⟨hq1R, _, hq12⟩ := Finset.mem_filter.mp hq1
      have ⟨hq2R, _, hq22⟩ := Finset.mem_filter.mp hq2
      obtain ⟨B1, -, rfl⟩ := Finset.mem_image.mp hq1R
      obtain ⟨B2, -, rfl⟩ := Finset.mem_image.mp hq2R
      exact Prod.ext rfl (hq12.trans hq22.symm)
    have hamb := thm_ambainis f hRne hR_hne hRm hRm' hRl hRl' hT
    simp only [Nat.cast_one, mul_one, Real.sqrt_one] at hamb
    have hcoeff : (2 / 35 : ℝ) ≤ 1 - 2 * Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3)) := by
      have hsq : Real.sqrt ((1 / 3 : ℝ) * (1 - 1 / 3)) ≤ 33 / 70 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    have hsqrt_le : Real.sqrt (k : ℝ) ≤ 35 * (T : ℝ) := by
      have h1 : (2 / 35 : ℝ) * Real.sqrt (k : ℝ) ≤ 2 * (T : ℝ) :=
        (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)).trans hamb
      linarith
    have hk_r : (k : ℝ) ≤ 1225 * (T : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg (k : ℝ)) hsqrt_le 2
      rw [Real.sq_sqrt (Nat.cast_nonneg k)] at hsq
      linarith
    exact_mod_cast hk_r

/-- **Theorem 4.4 / Theorem 1.4 (`thm:hazard-free-relationships`, `thm: main`)**:
`D_u(f) ≤ 200 * R_u(f)^2` and `D_u(f) ≤ 3001250 * Q_u(f)^4`. -/
theorem thm_hazard_free_relationships {n : ℕ} (f : Cslib.BooleanFunction n) :
    TernaryTree.uDepth f ≤ 200 * (uRandomizedComplexity f) ^ 2 ∧
      TernaryTree.uDepth f ≤ 3001250 * (uQuantumComplexity f) ^ 4 := by
  have ⟨h1, h2, h3, h4⟩ := thm_sbscc f
  have ⟨hR, hQ⟩ := lem_unstable_randomized_quantum_bs f
  have hD := (thm_algo_upper_bound f).2.2
  have hcc : uCertificateComplexity f ≤ 2 * uBlockSensitivity f := by omega
  have hD_bs : TernaryTree.uDepth f ≤ 2 * (uBlockSensitivity f) ^ 2 := by
    calc
      TernaryTree.uDepth f ≤ uCertificateComplexity f * uBlockSensitivity f := hD
      _ ≤ (2 * uBlockSensitivity f) * uBlockSensitivity f := Nat.mul_le_mul_right _ hcc
      _ = 2 * (uBlockSensitivity f) ^ 2 := by ring
  constructor
  · calc
      TernaryTree.uDepth f ≤ 2 * (uBlockSensitivity f) ^ 2 := hD_bs
      _ ≤ 2 * (10 * uRandomizedComplexity f) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hR 2)
      _ = 200 * (uRandomizedComplexity f) ^ 2 := by ring
  · calc
      TernaryTree.uDepth f ≤ 2 * (uBlockSensitivity f) ^ 2 := hD_bs
      _ ≤ 2 * (1225 * (uQuantumComplexity f) ^ 2) ^ 2 :=
        Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hQ 2)
      _ = 3001250 * (uQuantumComplexity f) ^ 4 := by ring

/-! ## Section 4.3: Monotone Functions (`lem:monsame`) -/

/-- Convert a Boolean decision tree `t` into a ternary tree simulating `t` with `unknown ↦ b`. -/
@[expose] def boolTreeWithDefault {ι : Type*} (b : Bool) :
    Cslib.DecisionTree ι Bool → TernaryTree ι K3
  | .leaf a => .leaf (.ofBool a)
  | .node i l r =>
    .node i (boolTreeWithDefault b l)
      (if b then boolTreeWithDefault b r else boolTreeWithDefault b l)
      (boolTreeWithDefault b r)

private def monotoneLiftTreeAux {ι : Type*} (t : Cslib.DecisionTree ι Bool) :
    TernaryTree ι K3 → TernaryTree ι K3
  | .leaf .true => .leaf .true
  | .leaf _ => (boolTreeWithDefault true t).map fun v => if v = .false then .false else .unknown
  | .node i a0 au a1 =>
    .node i (monotoneLiftTreeAux t a0) (monotoneLiftTreeAux t au) (monotoneLiftTreeAux t a1)

/-- Monotone lift of a Boolean decision tree `t`: runs `t` with `u ↦ 0` and (if needed) with
`u ↦ 1`, returning `.true` if `t(y^0) = 1`, `.false` if `t(y^1) = 0`, else `.unknown`. -/
def monotoneLiftTree {ι : Type*} (t : Cslib.DecisionTree ι Bool) :
    TernaryTree ι K3 :=
  monotoneLiftTreeAux t (boolTreeWithDefault false t)

private theorem eval_boolTreeWithDefault {n : ℕ} (b : Bool)
    (t : Cslib.DecisionTree (Fin n) Bool) (x : K3String n) :
    (boolTreeWithDefault b t).eval x = .ofBool (t.eval fun i => (x i).toOption.getD b) := by
  induction t with
  | leaf a => rfl
  | node i l r ihl ihr =>
    simp only [boolTreeWithDefault, TernaryTree.eval_node, Cslib.DecisionTree.eval_node]
    cases x i <;> cases b <;> simp [ihl, ihr]

private theorem depth_boolTreeWithDefault {ι : Type*} (b : Bool)
    (t : Cslib.DecisionTree ι Bool) :
    (boolTreeWithDefault b t).depth = t.depth := by
  induction t with
  | leaf => rfl
  | node i l r ihl ihr =>
    simp only [boolTreeWithDefault, TernaryTree.depth_node, Cslib.DecisionTree.depth_node, ihl, ihr]
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem eval_monotoneLiftTree {n : ℕ} (t : Cslib.DecisionTree (Fin n) Bool)
    (x : K3String n) :
    (monotoneLiftTree t).eval x =
      if t.eval (fun i => (x i).toOption.getD false) = true then .true
      else if t.eval (fun i => (x i).toOption.getD true) = false then .false
      else .unknown := by
  have hgo : ∀ s : TernaryTree (Fin n) K3,
      (monotoneLiftTreeAux t s).eval x =
        if s.eval x = .true then .true
        else if t.eval (fun i => (x i).toOption.getD true) = false then .false
        else .unknown := by
    intro s
    induction s with
    | leaf v =>
      cases v <;> simp [monotoneLiftTreeAux, eval_boolTreeWithDefault] <;>
        cases t.eval (fun i => (x i).toOption.getD true) <;> simp
    | node i a0 au a1 ih0 ihu ih1 =>
      cases hxi : x i <;> simp [monotoneLiftTreeAux, TernaryTree.eval_node, hxi, ih0, ihu, ih1]
  rw [monotoneLiftTree, hgo, eval_boolTreeWithDefault]
  cases t.eval (fun i => (x i).toOption.getD false) <;> simp

private theorem depth_monotoneLiftTree_le {ι : Type*} (t : Cslib.DecisionTree ι Bool) :
    (monotoneLiftTree t).depth ≤ 2 * t.depth := by
  have hgo : ∀ s : TernaryTree ι K3,
      (monotoneLiftTreeAux t s).depth ≤ s.depth + t.depth := by
    intro s
    induction s with
    | leaf v =>
      cases v <;> simp [monotoneLiftTreeAux, depth_boolTreeWithDefault]
    | node i a0 au a1 ih0 ihu ih1 =>
      simp only [monotoneLiftTreeAux, TernaryTree.depth_node]
      omega
  simpa [monotoneLiftTree, depth_boolTreeWithDefault,
    two_mul] using hgo (boolTreeWithDefault false t)

/-- Monotone characterization of `hazardFreeExt`: for monotone `f`, `f̃(x)` is determined by
`f(y^0)` and `f(y^1)` where `y^b` replaces all `unknown` bits of `x` by `b`. -/
theorem hazardFreeExt_of_isMonotone {n : ℕ} {f : Cslib.BooleanFunction n} (hm : IsMonotoneBool f)
    (x : K3String n) :
    hazardFreeExt f x =
      if f (fun i => (x i).toOption.getD false) = true then .true
      else if f (fun i => (x i).toOption.getD true) = false then .false
      else .unknown := by
  let y0 : Cslib.BitString n := fun i => (x i).toOption.getD false
  let y1 : Cslib.BitString n := fun i => (x i).toOption.getD true
  have hy0 : y0 ∈ resolutions x :=
    mem_resolutions_iff.mpr fun i b hi => by cases b <;> simp [y0, hi]
  have hy1 : y1 ∈ resolutions x :=
    mem_resolutions_iff.mpr fun i b hi => by cases b <;> simp [y1, hi]
  have hle0 : ∀ y ∈ resolutions x, ∀ i, y0 i = true → y i = true := fun y hy i hi => by
    cases hxi : x i with
    | true => exact mem_resolutions_iff.mp hy i true hxi
    | false => simp [y0, hxi] at hi
    | unknown => simp [y0, hxi] at hi
  have hle1 : ∀ y ∈ resolutions x, ∀ i, y i = true → y1 i = true := fun y hy i hi => by
    cases hxi : x i with
    | true => simp [y1, hxi]
    | false =>
      have := mem_resolutions_iff.mp hy i false hxi; rw [this] at hi; cases hi
    | unknown => simp [y1, hxi]
  by_cases h0 : f y0 = true
  · dsimp only [y0] at h0; simp only [h0, ↓reduceIte]
    exact (hazardFreeExt_eq_true_iff f x).mpr fun y hy => hm y0 y (hle0 y hy) h0
  · dsimp only [y0] at h0; simp only [h0]
    by_cases h1 : f y1 = false
    · dsimp only [y1] at h1; simp only [h1, ↓reduceIte]
      refine (hazardFreeExt_eq_false_iff f x).mpr fun y hy => ?_
      by_contra hyt
      have hyt' : f y = true := Bool.eq_true_of_not_eq_false hyt
      have := hm y y1 (hle1 y hy) hyt'
      rw [h1] at this; cases this
    · dsimp only [y1] at h1; simp only [h1]
      refine (hazardFreeExt_eq_unknown_iff f x).mpr
        ⟨⟨y0, hy0, Bool.eq_false_of_not_eq_true h0⟩,
         ⟨y1, hy1, Bool.eq_true_of_not_eq_false h1⟩⟩

private lemma pmf_toReal_support_finite {α : Type*} (μ : PMF α) (hfin : μ.support.Finite) :
    (Function.support fun a => (μ a).toReal).Finite :=
  hfin.subset fun a ha => by
    simp only [Function.mem_support, ne_eq] at ha
    rw [PMF.mem_support_iff]
    intro h0; exact ha (by simp [h0])

/-- Convert a finitely supported `PMF` back to `StdSimplex ℝ`. -/
private noncomputable def pmfToStdSimplexOfFinite {α : Type*} (μ : PMF α)
    (hfin : μ.support.Finite) : StdSimplex ℝ α where
  weights := Finsupp.ofSupportFinite (fun a => (μ a).toReal) (pmf_toReal_support_finite μ hfin)
  nonneg _ := ENNReal.toReal_nonneg
  total := by
    have hsum : ∑ a ∈ hfin.toFinset, (μ a).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top μ a)]
      have htsum : ∑ a ∈ hfin.toFinset, μ a = ∑' a, μ a := by
        rw [tsum_eq_sum fun a ha => (PMF.apply_eq_zero_iff μ a).mpr
          (fun hm => ha (hfin.mem_toFinset.mpr hm))]
      rw [htsum, μ.tsum_coe, ENNReal.toReal_one]
    rw [Finsupp.sum]
    have hsub : (Finsupp.ofSupportFinite (fun a => (μ a).toReal)
        (pmf_toReal_support_finite μ hfin)).support ⊆ hfin.toFinset := by
      intro a ha
      rw [Finsupp.mem_support_iff, Finsupp.ofSupportFinite_coe] at ha
      refine hfin.mem_toFinset.mpr ?_
      rw [PMF.mem_support_iff]; intro h0; exact ha (by simp [h0])
    rw [Finset.sum_subset hsub (fun a _ ha => by
      rw [Finsupp.notMem_support_iff] at ha; exact ha)]
    simpa [Finsupp.ofSupportFinite_coe] using hsum

private theorem lem_monsame_det {n : ℕ} (f : Cslib.BooleanFunction n) (hm : IsMonotoneBool f) :
    Cslib.DecisionTree.complexity f ≤ TernaryTree.uDepth f ∧
      TernaryTree.uDepth f ≤ 2 * Cslib.DecisionTree.complexity f := by
  constructor
  · obtain ⟨t, ht, htd⟩ := TernaryTree.exists_computes_depth_eq_uDepth f
    have hbool : (t.toBoolTree.map fun v => v == .true).Computes f := fun y => by
      rw [Cslib.DecisionTree.eval_map, TernaryTree.eval_toBoolTree,
        show (fun i => Cslib.Logic.Kleene.Value.ofBool (y i)) = ofBitString y from
          funext fun i => (ofBitString_apply y i).symm,
        ht, hazardFreeExt_ofBitString]
      cases f y <;> rfl
    have hmap_d : (t.toBoolTree.map fun v => v == .true).depth = t.toBoolTree.depth := by
      induction t.toBoolTree with
      | leaf => rfl
      | node _ _ _ ihl ihr => simp [Cslib.DecisionTree.map, Cslib.DecisionTree.depth_node, ihl,
        ihr]
    exact (Cslib.DecisionTree.complexity_le_depth hbool).trans
      (hmap_d.le.trans (t.depth_toBoolTree_le.trans htd.le))
  · obtain ⟨t, ht, htd⟩ := Cslib.DecisionTree.exists_computes_depth_eq_complexity f
    have hcomp : (monotoneLiftTree t).Computes (hazardFreeExt f) := fun x => by
      rw [eval_monotoneLiftTree, hazardFreeExt_of_isMonotone hm, ht, ht]
    exact (TernaryTree.uDepth_le_depth hcomp).trans
      ((depth_monotoneLiftTree_le t).trans (by rw [htd]))

private lemma uRandomizedComplexity_le_maxCost {n : ℕ} (f : Cslib.BooleanFunction n)
    (ν : RandomizedUTree (Fin n) K3)
    (hν : ∀ x, ν.errorProb (fun t => t.eval x = hazardFreeExt f x) ≤ (1 / 3 : ℝ≥0)) :
    uRandomizedComplexity f ≤ ν.maxCost (ternaryTreeRandomizedCost (Fin n) K3).cost :=
  (ternaryTreeRandomizedCost (Fin n) K3).simplexComplexity_le_maxCost
    (ε := 1 / 3) (R := fun x z => z = hazardFreeExt f x) hν

private theorem lem_monsame_rand {n : ℕ} (f : Cslib.BooleanFunction n) (hm : IsMonotoneBool f) :
    Cslib.QueryComplexity.randomizedComplexity (1 / 3) f ≤ uRandomizedComplexity f ∧
      uRandomizedComplexity f ≤ 64 * Cslib.QueryComplexity.randomizedComplexity (1 / 3) f := by
  classical
  constructor
  · -- Lower bound: map any randomized ternary tree to a Boolean tree via `toBoolTree`.
    have hhex : ∃ t : TernaryTree (Fin n) K3, ∀ x, t.eval x = hazardFreeExt f x :=
      let ⟨t, ht, _⟩ := TernaryTree.exists_computes (hazardFreeExt f); ⟨t, ht⟩
    obtain ⟨μ, hμ, hμd⟩ := (ternaryTreeRandomizedCost (Fin n) K3).exists_simplexComplexity_eq
      (ε := 1 / 3) (R := fun x z => z = hazardFreeExt f x) hhex
    let φ : TernaryTree (Fin n) K3 → Cslib.DecisionTree (Fin n) Bool :=
      fun t => t.toBoolTree.map fun v => v == .true
    let μB : Cslib.RandomizedDecisionTree (Fin n) Bool := StdSimplex.map φ μ
    have hBcomp : μB.Computes (1 / 3 : ℝ) f := fun y => by
      have hy := hμ (ofBitString y)
      refine le_trans ?_ hy
      rw [Cslib.RandomizedDecisionTree.errorProb]
      exact StdSimplex.errorProb_map_le _ _ φ μ fun t ht => by
        change t.eval (ofBitString y) = hazardFreeExt f (ofBitString y) at ht
        rw [Cslib.DecisionTree.eval_map, TernaryTree.eval_toBoolTree,
          show (fun i => Cslib.Logic.Kleene.Value.ofBool (y i)) = ofBitString y from
            funext fun i => (ofBitString_apply y i).symm,
          ht, hazardFreeExt_ofBitString]
        cases f y <;> rfl
    have hBd : μB.depth ≤ μ.maxCost TernaryTree.depth := by
      have hle := StdSimplex.maxCost_map_le TernaryTree.depth Cslib.DecisionTree.depth φ μ (d := 0)
        fun t => by
          have hmap_d : (t.toBoolTree.map fun v => v == .true).depth = t.toBoolTree.depth := by
            induction t.toBoolTree with
            | leaf => rfl
            | node _ _ _ ihl ihr => simp [Cslib.DecisionTree.map, Cslib.DecisionTree.depth_node,
              ihl, ihr]
          exact (hmap_d.le.trans t.depth_toBoolTree_le).trans_eq (add_zero _).symm
      simpa [μB, Cslib.RandomizedDecisionTree.depth] using hle
    exact (Cslib.QueryComplexity.randomizedComplexity_le_depth hBcomp).trans (hBd.trans hμd.le)
  · -- Upper bound: amplify Boolean randomized tree by `r = 16` (`32` runs) + `monotoneLiftTree`.
    have hhexB : ∃ t : Cslib.DecisionTree (Fin n) Bool, ∀ y, t.eval y = f y :=
      let ⟨t, ht, _⟩ := Cslib.DecisionTree.exists_computes f; ⟨t, ht⟩
    obtain ⟨μ, hμ, hμd⟩ :=
      (Cslib.DecisionTree.randomizedCost (Fin n) Bool).exists_simplexComplexity_eq
      (ε := 1 / 3) (R := fun y b => b = f y) hhexB
    have hμ_eq : Cslib.QueryComplexity.randomizedComplexity (1 / 3) f =
      μ.maxCost Cslib.DecisionTree.depth :=
      hμd.symm
    let P : PMF (Cslib.DecisionTree (Fin n) Bool) := Cslib.Probability.PMF.ofStdSimplex μ
    let C := Cslib.DecisionTree.randomizedCost (Fin n) Bool
    let runAll : ∀ {k : ℕ}, (Fin k → Cslib.DecisionTree (Fin n) Bool) →
        ((Fin k → Bool) → Bool) → Cslib.DecisionTree (Fin n) Bool :=
      fun ts g => (Cslib.DecisionTree.seqFin ts).map g
    let Pamp := C.amplify runAll P 16
    have hPsolves : C.Solves P (1 / 3) (fun y b => f y = b) Set.univ := fun y _ => by
      rw [Cslib.RandomizedCost.errorProb, Cslib.Probability.PMF.errorProb]
      have h := Cslib.Probability.PMF.toOuterMeasure_toReal_ofStdSimplex_setOf μ
        (fun t => ¬ t.eval y = f y)
      have h' : ((Cslib.Probability.PMF.ofStdSimplex μ).toOuterMeasure
          {t : Cslib.DecisionTree (Fin n) Bool | ¬ t.eval y = f y}).toReal =
          μ.errorProb (fun t => t.eval y = f y) := by
        simpa only [not_not] using h
      rw [show (fun t : Cslib.DecisionTree (Fin n) Bool => ¬ f y = C.eval t y) =
          (fun t => ¬ t.eval y = f y) by
            ext t; simp [C, Cslib.DecisionTree.randomizedCost, eq_comm]]
      change ((Cslib.Probability.PMF.ofStdSimplex μ).toOuterMeasure
          {t : Cslib.DecisionTree (Fin n) Bool | ¬ t.eval y = f y}).toReal ≤ (1 / 3 : ℝ)
      rw [h']
      exact_mod_cast hμ y
    have hPamp_solves : C.Solves Pamp ((4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 16)
        (fun y b => f y = b) Set.univ :=
      hPsolves.amplify (fun ts g y => by simp [C, Cslib.DecisionTree.randomizedCost, runAll])
        (by norm_num) 16
    have hPamp_fin : Pamp.support.Finite := by
      have hPfin : P.support.Finite := Cslib.Probability.PMF.finite_support_ofStdSimplex μ
      have hiid_fin : (Cslib.Probability.PMF.iid P 32).support.Finite := by
        let S : Set (Fin 32 → Cslib.DecisionTree (Fin n) Bool) :=
          Set.pi Set.univ fun _ => P.support
        have hS : S.Finite := Set.Finite.pi fun _ => hPfin
        exact hS.subset fun ts hts i _ =>
          (Cslib.Probability.PMF.mem_support_iid_iff P ts).mp hts i
      exact (hiid_fin.image _).subset fun t ht => by
        obtain ⟨ts, hts, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp ht
        exact ⟨ts, hts, rfl⟩
    have hPamp_cost : ∀ t ∈ Pamp.support, t.depth ≤ 32 * μ.maxCost Cslib.DecisionTree.depth := by
      intro t ht
      have hmax := C.maxCost_amplify_le (μ := P) (c := μ.maxCost Cslib.DecisionTree.depth)
        (fun {k d} ts g hts => by
          have hmap : ((Cslib.DecisionTree.seqFin ts).map g).depth =
              (Cslib.DecisionTree.seqFin ts).depth := by
            induction Cslib.DecisionTree.seqFin ts with
            | leaf => rfl
            | node _ _ _ ihl ihr => simp [Cslib.DecisionTree.map, Cslib.DecisionTree.depth_node,
              ihl, ihr]
          exact hmap.le.trans (Cslib.DecisionTree.depth_seqFin_le ts hts))
        (by
          refine Cslib.Probability.PMF.maxCost_le_iff.mpr fun t₀ ht₀ => ?_
          have ht₀' : t₀ ∈ μ.weights.support := by
            rw [Finsupp.mem_support_iff]
            intro h0
            rw [PMF.mem_support_iff] at ht₀
            exact ht₀ (by simp [P, h0])
          exact_mod_cast StdSimplex.le_maxCost ht₀') 16
      have hle := Cslib.Probability.PMF.le_maxCost ht |>.trans hmax
      exact_mod_cast hle
    let μ_amp : StdSimplex ℝ (Cslib.DecisionTree (Fin n) Bool) :=
      pmfToStdSimplexOfFinite Pamp hPamp_fin
    let μ_u : RandomizedUTree (Fin n) K3 := StdSimplex.map monotoneLiftTree μ_amp
    have hμ_u_err : ∀ x : K3String n,
        μ_u.errorProb (fun t => t.eval x = hazardFreeExt f x) ≤ (1 / 3 : ℝ≥0) := by
      intro x
      let y0 : Cslib.BitString n := fun i => (x i).toOption.getD false
      let y1 : Cslib.BitString n := fun i => (x i).toOption.getD true
      have herr_amp : ∀ y : Cslib.BitString n,
          μ_amp.errorProb (fun t => t.eval y = f y) ≤ 1 / 6 := fun y => by
        have h1 := hPamp_solves y (Set.mem_univ y)
        have h2 : (4 * (1 / 3 : ℝ) * (1 - 1 / 3)) ^ 16 ≤ 1 / 6 := by norm_num
        have h3 : μ_amp.errorProb (fun t => t.eval y = f y) = C.errorProb Pamp (fun y b => f y =
          b) y := by
          rw [StdSimplex.errorProb_eq_sum, Cslib.RandomizedCost.errorProb,
            Cslib.Probability.PMF.errorProb, PMF.toOuterMeasure_apply]
          rw [Finsupp.sum]
          have hsub : μ_amp.weights.support ⊆ hPamp_fin.toFinset := fun a ha => by
            rw [Finsupp.mem_support_iff] at ha
            refine hPamp_fin.mem_toFinset.mpr ?_
            rw [PMF.mem_support_iff]; intro h0; exact ha (by simp [μ_amp, pmfToStdSimplexOfFinite,
              h0])
          rw [Finset.sum_subset hsub (fun a _ ha => by
            rw [Finsupp.notMem_support_iff] at ha; simp [ha])]
          rw [tsum_eq_sum (s := hPamp_fin.toFinset) fun a ha => by
            have h0 : Pamp a = 0 := (PMF.apply_eq_zero_iff Pamp a).mpr fun hm =>
              ha (hPamp_fin.mem_toFinset.mpr hm)
            simp [Set.indicator_apply, h0]]
          rw [ENNReal.toReal_sum fun a _ => by
            simp only [Set.indicator_apply]
            split_ifs <;> simp [PMF.apply_ne_top]]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [μ_amp, pmfToStdSimplexOfFinite, Finsupp.ofSupportFinite_coe,
            Set.indicator_apply]
          by_cases he : a.eval y = f y
          · simp [C, Cslib.DecisionTree.randomizedCost, he]
          · have hne' : f y ≠ a.eval y := Ne.symm he
            simp [C, Cslib.DecisionTree.randomizedCost, he, hne']
        linarith
      have hmap_err : μ_u.errorProb (fun t => t.eval x = hazardFreeExt f x) ≤
          μ_amp.errorProb (fun t => t.eval y0 = f y0) +
            μ_amp.errorProb (fun t => t.eval y1 = f y1) := by
        have h1 : μ_u.errorProb (fun t => t.eval x = hazardFreeExt f x) ≤
            μ_amp.errorProb (fun t => t.eval y0 = f y0 ∧ t.eval y1 = f y1) :=
          StdSimplex.errorProb_map_le _ _ monotoneLiftTree μ_amp fun t ⟨ht0, ht1⟩ => by
            rw [eval_monotoneLiftTree, hazardFreeExt_of_isMonotone hm, ht0, ht1]
        refine h1.trans ?_
        rw [StdSimplex.errorProb_eq_sum, StdSimplex.errorProb_eq_sum, StdSimplex.errorProb_eq_sum,
          Finsupp.sum, Finsupp.sum, Finsupp.sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun t _ => ?_
        have hw := μ_amp.weights_nonneg t
        by_cases h0 : t.eval y0 = f y0 <;> by_cases h1' : t.eval y1 = f y1 <;> simp [h0, h1', hw]
      have := herr_amp y0; have := herr_amp y1
      change μ_u.errorProb (fun t => t.eval x = hazardFreeExt f x) ≤ (1 / 3 : ℝ)
      linarith
    have hμ_u_d : μ_u.maxCost (ternaryTreeRandomizedCost (Fin n) K3).cost ≤
        64 * μ.maxCost Cslib.DecisionTree.depth := by
      have hmap_le := StdSimplex.maxCost_map_le
        (fun t : Cslib.DecisionTree (Fin n) Bool => 2 * t.depth)
        (ternaryTreeRandomizedCost (Fin n) K3).cost monotoneLiftTree μ_amp (d := 0) (fun t =>
          (depth_monotoneLiftTree_le t).trans_eq (add_zero _).symm)
      rw [add_zero] at hmap_le
      refine hmap_le.trans ?_
      refine StdSimplex.maxCost_le_iff.mpr fun t ht => ?_
      have ht' : t ∈ Pamp.support := by
        rw [Finsupp.mem_support_iff] at ht
        rw [PMF.mem_support_iff]; intro h0
        exact ht (by simp [μ_amp, pmfToStdSimplexOfFinite, h0])
      have hle := hPamp_cost t ht'
      omega
    rw [hμ_eq]
    exact (uRandomizedComplexity_le_maxCost f μ_u hμ_u_err).trans hμ_u_d

private theorem lem_monsame_quant {n : ℕ} (f : Cslib.BooleanFunction n) (hm : IsMonotoneBool f) :
    boolQuantumComplexity f ≤ 2 * uQuantumComplexity f ∧
      uQuantumComplexity f ≤ 192 * boolQuantumComplexity f := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- `n = 0`: both `ComputesUQuantum` and `ComputesBoolQuantum` are empty, so both sInf are 0.
    have h1 : {T | ComputesBoolQuantum f T} = ∅ := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨W, _, U, ψ₀, out, hψ₀, _⟩
      have : ψ₀ = 0 := Subsingleton.elim _ _
      rw [this, norm_zero] at hψ₀; exact zero_ne_one hψ₀
    have h2 : {T | ComputesUQuantum f T} = ∅ := by
      ext T; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨W, _, U, ψ₀, out, hψ₀, _⟩
      have : ψ₀ = 0 := Subsingleton.elim _ _
      rw [this, norm_zero] at hψ₀; exact zero_ne_one hψ₀
    simp [boolQuantumComplexity_eq_sInf, uQuantumComplexity_eq_sInf, h1, h2]
  · constructor
    · -- `Q(f) ≤ 2 * Q_u(f)` via `Cslib.Quantum.exists_sim_value`.
      set T := uQuantumComplexity f
      have hT : ComputesUQuantum f T :=
        Nat.sInf_mem (s := {k | ComputesUQuantum f k}) ⟨n, computesUQuantum_self hn f⟩
      obtain ⟨W, _, U, ψ₀, out, hψ₀, hsucc⟩ := hT
      obtain ⟨Vsim, φ₀, hφ₀, hsim⟩ := Cslib.Quantum.exists_sim_value (Equiv.refl (Fin n))
        (Cslib.Quantum.addStep (V := ZMod 3)) (0 : ZMod 3) (1 : ZMod 3) U ψ₀ T
      let outB : Fin n × Bool × ZMod 3 × W → Bool := fun (i, _, v, w) => out (i, v, w) == .true
      have hcompB : ComputesBoolQuantum f (2 * T) := by
        refine ⟨ZMod 3 × W, inferInstance, Vsim, φ₀, outB, hφ₀.trans hψ₀, fun y => ?_⟩
        have hprob := hsim y (Finset.univ.filter fun p => out p = .ofBool (f y))
        have hsub : (Finset.univ.filter fun p => out p = .ofBool (f y)).map
              (Cslib.Quantum.embedOutcome (Equiv.refl (Fin n))) ⊆
            Finset.univ.filter fun q => outB q = f y := by
          intro q hq
          obtain ⟨⟨i, v, w⟩, hp, rfl⟩ := Finset.mem_map.mp hq
          have hout := (Finset.mem_filter.mp hp).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [outB, Cslib.Quantum.embedOutcome_apply, Equiv.refl_apply, hout]
          cases f y <;> rfl
        have hle1 : (2 / 3 : ℝ) ≤
            Cslib.Quantum.measureProb
              (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) U ψ₀
                (fun i => if y i then 1 else 0) T)
              (Finset.univ.filter fun p => out p = .ofBool (f y)) := by
          have heq : (fun i : Fin n => if y i then (1 : ZMod 3) else 0) =
              fun i => k3EquivZMod3 (ofBitString y i) := by
            funext i; rw [ofBitString_apply]; cases y i <;> rfl
          rw [heq, ← hazardFreeExt_ofBitString f y]
          exact hsucc (ofBitString y)
        exact hle1.trans (hprob.symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ => sq_nonneg _))
      exact Nat.sInf_le hcompB
    · -- `Q_u(f) ≤ 192 * Q(f)`: amplify `A` (`32 * T`), simulate `A₀, A₁` (`96 * T` each),
      -- compose with `valueSeq` (`192 * T`).
      have hexB : {T | ComputesBoolQuantum f T}.Nonempty := by
        obtain ⟨W, _, U, ψ₀, out, hψ₀, hsucc⟩ := computesUQuantum_self hn f
        obtain ⟨Vsim, φ₀, hφ₀, hsim⟩ := Cslib.Quantum.exists_sim_value (Equiv.refl (Fin n))
          (Cslib.Quantum.addStep (V := ZMod 3)) (0 : ZMod 3) (1 : ZMod 3) U ψ₀ n
        refine ⟨2 * n, ZMod 3 × W, inferInstance, Vsim, φ₀,
          fun (i, _, v, w) => out (i, v, w) == .true, hφ₀.trans hψ₀, fun y => ?_⟩
        have hprob := hsim y (Finset.univ.filter fun p => out p = .ofBool (f y))
        have hsub : (Finset.univ.filter fun p => out p = .ofBool (f y)).map
              (Cslib.Quantum.embedOutcome (Equiv.refl (Fin n))) ⊆
            Finset.univ.filter fun q => (out (q.1, q.2.2.1, q.2.2.2) == .true) = f y := by
          intro q hq
          obtain ⟨⟨i, v, w⟩, hp, rfl⟩ := Finset.mem_map.mp hq
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [Cslib.Quantum.embedOutcome_apply, Equiv.refl_apply,
            (Finset.mem_filter.mp hp).2]
          cases f y <;> rfl
        have hle1 : (2 / 3 : ℝ) ≤
            Cslib.Quantum.measureProb
              (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) U ψ₀
                (fun i => if y i then 1 else 0) n)
              (Finset.univ.filter fun p => out p = .ofBool (f y)) := by
          have heq : (fun i : Fin n => if y i then (1 : ZMod 3) else 0) =
              fun i => k3EquivZMod3 (ofBitString y i) := by
            funext i; rw [ofBitString_apply]; cases y i <;> rfl
          rw [heq, ← hazardFreeExt_ofBitString f y]; exact hsucc (ofBitString y)
        exact hle1.trans (hprob.symm.trans_le (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun _ _ _ => sq_nonneg _))
      set T := boolQuantumComplexity f
      have hT : ComputesBoolQuantum f T := Nat.sInf_mem hexB
      obtain ⟨W, _, U, ψ₀, out, hψ₀, hsucc⟩ := boolQuantumAmplify f hT
      let σ0 : Fin n → ZMod 3 → Bool := fun _ v => (k3EquivZMod3.symm v).toOption.getD false
      let σ1 : Fin n → ZMod 3 → Bool := fun _ v => (k3EquivZMod3.symm v).toOption.getD true
      obtain ⟨V0, hV0⟩ := simPhaseByValue σ0 U ψ₀
      obtain ⟨V1, hV1⟩ := simPhaseByValue σ1 U ψ₀
      let T1 := 3 * (32 * T)
      let ψ1 := embedBoolToValue ψ₀
      have hψ1 : ‖ψ1‖ = 1 := (embedBoolToValue.norm_map ψ₀).trans hψ₀
      let Ucomb := valueSeq T1 V0 V1
      let ψcomb := valuePairInit ψ1 ψ1
      let outComb : Fin n × ZMod 3 × (Bool × W) × (Fin n × ZMod 3 × Bool × W) → K3 :=
        fun (i, _, ⟨c, w⟩, q0) =>
          if out (q0.1, q0.2.2) = true then .true
          else if out (i, c, w) = false then .false
          else .unknown
      have hcompU : ComputesUQuantum f (T1 + T1) := by
        refine ⟨(Bool × W) × (Fin n × ZMod 3 × Bool × W), inferInstance, Ucomb, ψcomb, outComb,
          norm_valuePairInit hψ1 hψ1, fun x => ?_⟩
        let z : Fin n → ZMod 3 := fun i => k3EquivZMod3 (x i)
        let y0 : Cslib.BitString n := fun i => σ0 i (z i)
        let y1 : Cslib.BitString n := fun i => σ1 i (z i)
        let S0 : Finset (Fin n × ZMod 3 × Bool × W) :=
          Finset.univ.filter fun q => q.2.1 = 0 ∧ out (q.1, q.2.2) = f y0
        let S1 : Finset (Fin n × ZMod 3 × Bool × W) :=
          Finset.univ.filter fun q => q.2.1 = 0 ∧ out (q.1, q.2.2) = f y1
        have hsub : (Finset.univ.filter fun p : Fin n × ZMod 3 × (Bool × W) ×
              (Fin n × ZMod 3 × Bool × W) => (p.1, p.2.1, p.2.2.1) ∈ S1 ∧ p.2.2.2 ∈ S0) ⊆
            Finset.univ.filter fun p => outComb p = hazardFreeExt f x := by
          intro ⟨i, v, ⟨c, w⟩, q0⟩ hp
          have ⟨h1, h0⟩ := (Finset.mem_filter.mp hp).2
          have ho1 := (Finset.mem_filter.mp h1).2.2
          have ho0 := (Finset.mem_filter.mp h0).2.2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          have hy0_eq : y0 = fun i => (x i).toOption.getD false := by
            funext j; simp [y0, σ0, z]
          have hy1_eq : y1 = fun i => (x i).toOption.getD true := by
            funext j; simp [y1, σ1, z]
          rw [hazardFreeExt_of_isMonotone hm, ← hy0_eq, ← hy1_eq]
          simp only [outComb, ho0, ho1]
        have hprod_eq := measureProb_runValue_valueSeq (Cslib.Quantum.addStep (V := ZMod 3))
          T1 T1 V0 V1 ψ1 ψ1 z S0 S1
        have hprob0 : (5 / 6 : ℝ) ≤
            Cslib.Quantum.measureProb
              (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) V0 ψ1 z T1) S0 := by
          rw [hV0 z (32 * T), measureProb_embedBoolToValue]; exact hsucc y0
        have hprob1 : (5 / 6 : ℝ) ≤
            Cslib.Quantum.measureProb
              (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) V1 ψ1 z T1) S1 := by
          rw [hV1 z (32 * T), measureProb_embedBoolToValue]; exact hsucc y1
        have h23 : (2 / 3 : ℝ) ≤ (5 / 6 : ℝ) * (5 / 6 : ℝ) := by norm_num
        have hmul : (5 / 6 : ℝ) * (5 / 6 : ℝ) ≤
            Cslib.Quantum.measureProb
                (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) V1 ψ1 z T1) S1 *
              Cslib.Quantum.measureProb
                (Cslib.Quantum.runValue (Cslib.Quantum.addStep (V := ZMod 3)) V0 ψ1 z T1) S0 :=
          mul_le_mul hprob1 hprob0 (by norm_num) (Cslib.Quantum.measureProb_nonneg _ _)
        exact (h23.trans (hmul.trans_eq hprod_eq.symm)).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
      have h192 : T1 + T1 = 192 * T := by dsimp [T1]; ring
      rw [h192] at hcompU
      exact Nat.sInf_le hcompU

/-- **Lemma 1.3 (`lem:monsame`) of `arXiv:2507.00148`**:
For any monotone Boolean function `f`, the deterministic, randomized, and quantum `u`-query
complexities are within constant factors of their Boolean counterparts:
- `D(f) ≤ D_u(f) ≤ 2 * D(f)`
- `R(f) ≤ R_u(f) ≤ 64 * R(f)`
- `Q(f) ≤ 2 * Q_u(f)` and `Q_u(f) ≤ 192 * Q(f)`. -/
theorem lem_monsame {n : ℕ} (f : Cslib.BooleanFunction n) (hm : IsMonotoneBool f) :
    (Cslib.DecisionTree.complexity f ≤ TernaryTree.uDepth f ∧
      TernaryTree.uDepth f ≤ 2 * Cslib.DecisionTree.complexity f) ∧
    (Cslib.QueryComplexity.randomizedComplexity (1 / 3) f ≤ uRandomizedComplexity f ∧
      uRandomizedComplexity f ≤ 64 * Cslib.QueryComplexity.randomizedComplexity (1 / 3) f) ∧
    (boolQuantumComplexity f ≤ 2 * uQuantumComplexity f ∧
      uQuantumComplexity f ≤ 192 * boolQuantumComplexity f) :=
  ⟨lem_monsame_det f hm, lem_monsame_rand f hm, lem_monsame_quant f hm⟩

/-! ## Definition 1.4: Monotone Multiplexer `mMUX_n` -/

/-- `mMUX_n` is a monotone Boolean function for every `n`. -/
theorem mMuxFun_isMonotone (n : ℕ) : IsMonotoneBool (mMuxFun n) := by
  intro z₁ z₂ hle hz₁
  have hxle : ∀ i : Fin n, z₁ (mMuxIdxEquiv n (Sum.inl i)) = true →
      z₂ (mMuxIdxEquiv n (Sum.inl i)) = true := fun i => hle _
  set x₁ : Cslib.BitString n := fun i => z₁ (mMuxIdxEquiv n (Sum.inl i))
  set x₂ : Cslib.BitString n := fun i => z₂ (mMuxIdxEquiv n (Sum.inl i))
  set w₁ := (Finset.univ.filter fun i => x₁ i = true).card
  set w₂ := (Finset.univ.filter fun i => x₂ i = true).card
  have hwle : w₁ ≤ w₂ := Finset.card_le_card fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxle i (Finset.mem_filter.mp hi).2⟩
  dsimp only [mMuxFun_apply] at hz₁ ⊢
  change (if hw : w₁ < n / 2 then false else if hw' : n / 2 < w₁ then true
    else z₁ (mMuxIdxEquiv n (Sum.inr ⟨x₁, by omega⟩))) = true at hz₁
  change (if hw : w₂ < n / 2 then false else if hw' : n / 2 < w₂ then true
    else z₂ (mMuxIdxEquiv n (Sum.inr ⟨x₂, by omega⟩))) = true
  by_cases h1 : w₁ < n / 2
  · simp [h1] at hz₁
  · by_cases h2 : n / 2 < w₁
    · have h2' : n / 2 < w₂ := lt_of_lt_of_le h2 hwle
      have h1' : ¬ w₂ < n / 2 := by omega
      simp [h1', h2']
    · have hw1_eq : w₁ = n / 2 := by omega
      simp only [h1, h2, ↓reduceDIte] at hz₁
      by_cases h2' : n / 2 < w₂
      · have h1' : ¬ w₂ < n / 2 := by omega
        simp [h1', h2']
      · have hw2_eq : w₂ = n / 2 := by omega
        have h1' : ¬ w₂ < n / 2 := by omega
        simp only [h1', h2', ↓reduceDIte]
        have hx_eq : x₁ = x₂ := by
          have hsub : (Finset.univ.filter fun i => x₁ i = true) ⊆
              Finset.univ.filter fun i => x₂ i = true := fun i hi =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxle i (Finset.mem_filter.mp hi).2⟩
          have heq : (Finset.univ.filter fun i => x₁ i = true) =
              Finset.univ.filter fun i => x₂ i = true :=
            Finset.eq_of_subset_of_card_le hsub (by omega)
          funext i
          have hi := Finset.ext_iff.mp heq i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          cases hx1 : x₁ i <;> cases hx2 : x₂ i <;> simp_all
        have hsub_eq : (⟨x₁, hw1_eq⟩ : {s : Cslib.BitString n //
            (Finset.univ.filter fun i => s i = true).card = n / 2}) = ⟨x₂, hw2_eq⟩ :=
          Subtype.ext hx_eq
        rw [← hsub_eq]
        exact hle _ hz₁

private noncomputable def mMuxQuerySel (n : ℕ) : (l : List (Fin n)) → Cslib.BitString n →
    Cslib.DecisionTree (Fin (n + n.choose (n / 2))) Bool
  | [], x =>
    let w := (Finset.univ.filter fun i => x i = true).card
    if hw : w < n / 2 then .leaf false
    else if hw' : n / 2 < w then .leaf true
    else .node (mMuxIdxEquiv n (Sum.inr ⟨x, by omega⟩)) (.leaf false) (.leaf true)
  | i :: ls, x =>
    .node (mMuxIdxEquiv n (Sum.inl i))
      (mMuxQuerySel n ls (Function.update x i false))
      (mMuxQuerySel n ls (Function.update x i true))

/-- **Definition 1.4 (`mMUX_n`)**: For every `n ≥ 1`, `D(mMUX_n) = n + 1` (and hence
`D_u(mMUX_n) ≤ 2 * (n + 1)` by Lemma 1.3). -/
theorem mMuxFun_depth_eq (n : ℕ) (hn : 1 ≤ n) :
    Cslib.DecisionTree.complexity (mMuxFun n) = n + 1 ∧
      TernaryTree.uDepth (mMuxFun n) ≤ 2 * (n + 1) := by
  have hD : Cslib.DecisionTree.complexity (mMuxFun n) = n + 1 := by
    refine le_antisymm ?_ ?_
    · -- Upper bound: query all `n` selector bits, then 1 data bit iff weight `w = n / 2`.
      have heval : ∀ (l : List (Fin n)) (x : Cslib.BitString n)
          (z : Cslib.BitString (n + n.choose (n / 2))),
          (mMuxQuerySel n l x).eval z =
            let x' : Cslib.BitString n :=
              fun j => if j ∈ l then z (mMuxIdxEquiv n (Sum.inl j)) else x j
            let w := (Finset.univ.filter fun i => x' i = true).card
            if hw : w < n / 2 then false
            else if hw' : n / 2 < w then true
            else z (mMuxIdxEquiv n (Sum.inr ⟨x', by omega⟩)) := by
        intro l
        induction l with
        | nil =>
          intro x z
          simp only [mMuxQuerySel, List.not_mem_nil, ↓reduceIte]
          split_ifs with h1 h2
          · rfl
          · rfl
          · rw [Cslib.DecisionTree.eval_node]
            cases z (mMuxIdxEquiv n (Sum.inr ⟨x, by omega⟩)) <;> rfl
        | cons i ls ih =>
          intro x z
          simp only [mMuxQuerySel, Cslib.DecisionTree.eval_node]
          let F : Cslib.BitString n → Bool := fun x' =>
            let w := (Finset.univ.filter fun j => x' j = true).card
            if hw : w < n / 2 then false
            else if hw' : n / 2 < w then true
            else z (mMuxIdxEquiv n (Sum.inr ⟨x', by omega⟩))
          cases hz : z (mMuxIdxEquiv n (Sum.inl i)) <;>
            simp only [Bool.cond_false, Bool.cond_true, ih]
          · have heq : (fun j : Fin n => if j ∈ ls then z (mMuxIdxEquiv n (Sum.inl j))
                else Function.update x i false j) =
              (fun j : Fin n => if j ∈ i :: ls then z (mMuxIdxEquiv n (Sum.inl j)) else x j) := by
              funext j; by_cases hjl : j ∈ ls
              · simp [hjl]
              · by_cases hji : j = i
                · subst hji; simp [hz]
                · simp [hjl, hji]
            exact congrArg F heq
          · have heq : (fun j : Fin n => if j ∈ ls then z (mMuxIdxEquiv n (Sum.inl j))
                else Function.update x i true j) =
              (fun j : Fin n => if j ∈ i :: ls then z (mMuxIdxEquiv n (Sum.inl j)) else x j) := by
              funext j; by_cases hjl : j ∈ ls
              · simp [hjl]
              · by_cases hji : j = i
                · subst hji; simp [hz]
                · simp [hjl, hji]
            exact congrArg F heq
      have hdepth : ∀ (l : List (Fin n)) (x : Cslib.BitString n),
          (mMuxQuerySel n l x).depth ≤ l.length + 1 := by
        intro l
        induction l with
        | nil =>
          intro x; simp only [mMuxQuerySel, List.length_nil, zero_add]
          split_ifs <;> simp [Cslib.DecisionTree.depth_leaf, Cslib.DecisionTree.depth_node]
        | cons i ls ih =>
          intro x
          simp only [mMuxQuerySel, Cslib.DecisionTree.depth_node, List.length_cons]
          have h0 := ih (Function.update x i false)
          have h1 := ih (Function.update x i true)
          omega
      let tree := mMuxQuerySel n (Finset.univ : Finset (Fin n)).toList (fun _ => false)
      have hcomp : tree.Computes (mMuxFun n) := fun z => by
        rw [heval]
        simp [mMuxFun_apply]
      exact (Cslib.DecisionTree.complexity_le_depth hcomp).trans
        ((hdepth _ _).trans_eq (by simp))
    · -- Lower bound: adversary answering `true` for the first `n / 2` selector queries,
      -- `false` for remaining selector queries, and `false` for all data queries.
      rw [Cslib.DecisionTree.le_complexity_iff]
      intro t ht
      let m := n / 2
      have hm_lt : m < n := by omega
      have hadv' : ∀ (s : Cslib.DecisionTree (Fin (n + n.choose m)) Bool)
          (Qs : Finset (Fin n)) (Qd : Finset {x : Cslib.BitString n //
            (Finset.univ.filter fun i => x i = true).card = m})
          (Tset : Finset (Fin n)),
          Tset ⊆ Qs → Tset.card ≤ m →
          ((Qs \ Tset).Nonempty → Tset.card = m) →
          (∀ z : Cslib.BitString (n + n.choose m),
            (∀ i ∈ Qs, z (mMuxIdxEquiv n (Sum.inl i)) = decide (i ∈ Tset)) →
            (∀ r ∈ Qd, z (mMuxIdxEquiv n (Sum.inr r)) = false) →
            s.eval z = mMuxFun n z) →
          (n - Qs.card) + (if (∃ x : {r : Cslib.BitString n //
              (Finset.univ.filter fun i => r i = true).card = m},
              (∀ i ∈ Qs, x.1 i = decide (i ∈ Tset)) ∧ x ∈ Qd) then 0 else 1) ≤ s.depth := by
        intro s
        induction s with
        | leaf b =>
          intro Qs Qd Tset hTsub hTle hinv hs
          simp only [Cslib.DecisionTree.depth_leaf]
          by_cases hQfull : Qs.card = n
          · have hQs_u : Qs = Finset.univ := Finset.eq_univ_of_card Qs (by simpa using hQfull)
            have hTcard : Tset.card = m := by
              by_cases hne : (Qs \ Tset).Nonempty
              · exact hinv hne
              · have hsub : Qs ⊆ Tset := Finset.sdiff_eq_empty_iff_subset.mp
                  (Finset.not_nonempty_iff_eq_empty.mp hne)
                have := Finset.card_le_card hsub; omega
            let x0 : {r : Cslib.BitString n //
                (Finset.univ.filter fun i => r i = true).card = m} :=
              ⟨fun i => decide (i ∈ Tset), by simpa using hTcard⟩
            by_cases hxQ : x0 ∈ Qd
            · have : ∃ x : {r : Cslib.BitString n //
                  (Finset.univ.filter fun i => r i = true).card = m},
                  (∀ i ∈ Qs, x.1 i = decide (i ∈ Tset)) ∧ x ∈ Qd := ⟨x0, fun _ _ => rfl, hxQ⟩
              simp [hQfull, this]
            · -- `x0 ∉ Qd`: setting data bit `x0` to `false` vs `true` gives opposite answers!
              exfalso
              let z0 : Cslib.BitString (n + n.choose m) := fun k =>
                match (mMuxIdxEquiv n).symm k with
                | Sum.inl i => decide (i ∈ Tset)
                | Sum.inr _ => false
              let z1 : Cslib.BitString (n + n.choose m) := fun k =>
                match (mMuxIdxEquiv n).symm k with
                | Sum.inl i => decide (i ∈ Tset)
                | Sum.inr r => decide (r = x0)
              have h0 := hs z0 (fun i _ => by simp [z0]) (fun r _ => by simp [z0])
              have h1 := hs z1 (fun i _ => by simp [z1]) (fun r hr => by
                have hne : r ≠ x0 := fun h => hxQ (h ▸ hr)
                simp [z1, hne])
              have he0 : mMuxFun n z0 = false := by
                have hw : (Finset.univ.filter fun i => z0 (mMuxIdxEquiv n (Sum.inl i)) =
                  true).card = m := by
                  simpa [z0] using hTcard
                dsimp only [mMuxFun_apply, m] at hw ⊢
                split_ifs with h1 h2
                · rfl
                · omega
                · simp [z0]
              have he1 : mMuxFun n z1 = true := by
                have hw : (Finset.univ.filter fun i => z1 (mMuxIdxEquiv n (Sum.inl i)) =
                  true).card = m := by
                  simpa [z1] using hTcard
                have hxeq : (⟨fun i => z1 (mMuxIdxEquiv n (Sum.inl i)), hw⟩ :
                    {r : Cslib.BitString n //
                      (Finset.univ.filter fun i => r i = true).card = m}) = x0 :=
                  Subtype.ext (by funext i; simp [z1, x0])
                dsimp only [mMuxFun_apply, m] at hw ⊢
                split_ifs with h1 h2
                · omega
                · rfl
                · rw [show (⟨fun i => z1 (mMuxIdxEquiv n (Sum.inl i)), _⟩ :
                      {r : Cslib.BitString n //
                        (Finset.univ.filter fun i => r i = true).card = n / 2}) = x0 from hxeq]
                  simp [z1]
              simp only [Cslib.DecisionTree.eval_leaf] at h0 h1
              rw [he0] at h0; rw [he1] at h1
              exact absurd (h0.symm.trans h1) (by decide)
          · -- `Qs.card < n`: setting all unqueried selector bits to `true` gives weight `> m`,
            -- while setting all unqueried selector bits to `false` gives weight `≤ m` (with all
            -- data `false`)!
            exfalso
            have hQlt : Qs.card < n :=
              lt_of_le_of_ne ((Finset.card_le_univ Qs).trans_eq (Fintype.card_fin n)) hQfull
            let z0 : Cslib.BitString (n + n.choose m) := fun k =>
              match (mMuxIdxEquiv n).symm k with
              | Sum.inl i => decide (i ∈ Tset)
              | Sum.inr _ => false
            let z1 : Cslib.BitString (n + n.choose m) := fun k =>
              match (mMuxIdxEquiv n).symm k with
              | Sum.inl i => decide (i ∈ Tset ∨ i ∉ Qs)
              | Sum.inr _ => false
            have h0 := hs z0 (fun i _ => by simp [z0]) (fun r _ => by simp [z0])
            have h1 := hs z1 (fun i hi => by simp [z1, hi]) (fun r _ => by simp [z1])
            have hw0 : (Finset.univ.filter fun i => z0 (mMuxIdxEquiv n (Sum.inl i)) =
              true).card ≤ m := by
              simpa [z0] using hTle
            have he0 : mMuxFun n z0 = false := by
              simp only [mMuxFun_apply]
              split_ifs with ha hb
              · rfl
              · omega
              · simp [z0]
            have hw1 : m < (Finset.univ.filter fun i => z1 (mMuxIdxEquiv n (Sum.inl i)) =
              true).card := by
              have hsub : (Finset.univ.filter fun i => z1 (mMuxIdxEquiv n (Sum.inl i)) = true) =
                  Tset ∪ (Finset.univ \ Qs) := by
                ext i; simp [z1]
              have hdisj : Disjoint Tset (Finset.univ \ Qs) :=
                Finset.disjoint_left.mpr fun i hiT hiS =>
                (Finset.mem_sdiff.mp hiS).2 (hTsub hiT)
              rw [hsub, Finset.card_union_of_disjoint hdisj,
                Finset.card_sdiff_of_subset (Finset.subset_univ Qs), Finset.card_univ,
                Fintype.card_fin]
              by_cases hne : (Qs \ Tset).Nonempty
              · have := hinv hne; omega
              · have hsub' : Qs ⊆ Tset := Finset.sdiff_eq_empty_iff_subset.mp
                  (Finset.not_nonempty_iff_eq_empty.mp hne)
                have hTeq : Tset.card = Qs.card :=
                  le_antisymm (Finset.card_le_card hTsub) (Finset.card_le_card hsub')
                omega
            have he1 : mMuxFun n z1 = true := by
              dsimp only [mMuxFun_apply, m] at hw1 ⊢
              split_ifs <;> first | omega | rfl
            simp only [Cslib.DecisionTree.eval_leaf] at h0 h1
            rw [he0] at h0; rw [he1] at h1
            exact absurd (h0.symm.trans h1) (by decide)
        | node k l r ihl ihr =>
          intro Qs Qd Tset hTsub hTle hinv hs
          simp only [Cslib.DecisionTree.depth_node]
          cases hk : (mMuxIdxEquiv n).symm k with
          | inl i =>
            by_cases hiQ : i ∈ Qs
            · by_cases hiT : i ∈ Tset
              · have hr := ihr Qs Qd Tset hTsub hTle hinv fun z hz1 hz2 => by
                  have hzi : z k = true := by
                    have h := hz1 i hiQ
                    have hk' : k = mMuxIdxEquiv n (Sum.inl i) := by
                      rw [← hk, Equiv.apply_symm_apply]
                    rw [hk', h]; simp [hiT]
                  simpa [Cslib.DecisionTree.eval_node, hzi] using hs z hz1 hz2
                omega
              · have hl := ihl Qs Qd Tset hTsub hTle hinv fun z hz1 hz2 => by
                  have hzi : z k = false := by
                    have h := hz1 i hiQ
                    have hk' : k = mMuxIdxEquiv n (Sum.inl i) := by
                      rw [← hk, Equiv.apply_symm_apply]
                    rw [hk', h]; simp [hiT]
                  simpa [Cslib.DecisionTree.eval_node, hzi] using hs z hz1 hz2
                omega
            · by_cases hTlt : Tset.card < m
              · -- Answer `true`: add `i` to both `Qs` and `Tset`.
                let Qs' := insert i Qs
                let Tset' := insert i Tset
                have hQcard' : Qs'.card = Qs.card + 1 := Finset.card_insert_of_notMem hiQ
                have hiT : i ∉ Tset := fun h => hiQ (hTsub h)
                have hTcard' : Tset'.card = Tset.card + 1 := Finset.card_insert_of_notMem hiT
                have hinv' : (Qs' \ Tset').Nonempty → Tset'.card = m := by
                  rintro ⟨j, hj⟩
                  have h1 : j ∈ Qs \ Tset := by
                    rw [Finset.mem_sdiff] at hj ⊢
                    refine ⟨(Finset.mem_insert.mp hj.1).resolve_left ?_,
                      fun h => hj.2 (Finset.mem_insert_of_mem h)⟩
                    intro hji; exact hj.2 (hji ▸ Finset.mem_insert_self i Tset)
                  have := hinv ⟨j, h1⟩; omega
                have hr := ihr Qs' Qd Tset' (Finset.insert_subset_insert i hTsub) (by omega) hinv'
                  fun z hz1 hz2 => by
                    have hzi : z k = true := by
                      have h := hz1 i (Finset.mem_insert_self _ _)
                      have hk' : k = mMuxIdxEquiv n (Sum.inl i) := by
                        rw [← hk, Equiv.apply_symm_apply]
                      rw [hk', h]; simp [Tset']
                    have hz1' : ∀ j ∈ Qs, z (mMuxIdxEquiv n (Sum.inl j)) = decide (j ∈ Tset) :=
                      fun j hj => by
                      have hji : j ≠ i := fun heq => hiQ (heq ▸ hj)
                      simpa [Tset', hji] using hz1 j (Finset.mem_insert_of_mem hj)
                    simpa [Cslib.DecisionTree.eval_node, hzi] using hs z hz1' hz2
                rw [hQcard'] at hr
                have hQle : Qs.card < n := by
                  have hlt := Finset.card_lt_card
                    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ Qs,
                    fun h => hiQ (h ▸ Finset.mem_univ i)⟩)
                  simpa using hlt
                by_cases hcond : ∃ x : {r : Cslib.BitString n //
                    (Finset.univ.filter fun j => r j = true).card = m},
                    (∀ j ∈ Qs', x.1 j = decide (j ∈ Tset')) ∧ x ∈ Qd
                · have hcond0 : ∃ x : {r : Cslib.BitString n //
                      (Finset.univ.filter fun j => r j = true).card = m},
                      (∀ j ∈ Qs, x.1 j = decide (j ∈ Tset)) ∧ x ∈ Qd := by
                    obtain ⟨x, hx1, hx2⟩ := hcond
                    refine ⟨x, fun j hj => ?_, hx2⟩
                    have hji : j ≠ i := fun h => hiQ (h ▸ hj)
                    simpa [Tset', hji] using hx1 j (Finset.mem_insert_of_mem hj)
                  simp only [hcond, ↓reduceIte] at hr
                  simp only [hcond0, ↓reduceIte]
                  omega
                · simp only [hcond, ↓reduceIte] at hr
                  split_ifs <;> omega
              · -- `Tset.card = m`: answer `false` (add `i` to `Qs`, keep `Tset`).
                let Qs' := insert i Qs
                have hQcard' : Qs'.card = Qs.card + 1 := Finset.card_insert_of_notMem hiQ
                have hTcard_eq : Tset.card = m := by omega
                have hl := ihl Qs' Qd Tset (hTsub.trans (Finset.subset_insert i Qs)) hTle
                  (fun _ => hTcard_eq) fun z hz1 hz2 => by
                    have hzi : z k = false := by
                      have h := hz1 i (Finset.mem_insert_self _ _)
                      have hk' : k = mMuxIdxEquiv n (Sum.inl i) := by
                        rw [← hk, Equiv.apply_symm_apply]
                      have hiT : i ∉ Tset := fun h' => hiQ (hTsub h')
                      rw [hk', h]; simp [hiT]
                    have hz1' : ∀ j ∈ Qs, z (mMuxIdxEquiv n (Sum.inl j)) = decide (j ∈ Tset) :=
                      fun j hj => hz1 j (Finset.mem_insert_of_mem hj)
                    simpa [Cslib.DecisionTree.eval_node, hzi] using hs z hz1' hz2
                rw [hQcard'] at hl
                have hQle : Qs.card < n := by
                  have hlt := Finset.card_lt_card
                    (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ Qs,
                    fun h => hiQ (h ▸ Finset.mem_univ i)⟩)
                  simpa using hlt
                by_cases hcond : ∃ x : {r : Cslib.BitString n //
                    (Finset.univ.filter fun j => r j = true).card = m},
                    (∀ j ∈ Qs', x.1 j = decide (j ∈ Tset)) ∧ x ∈ Qd
                · have hcond0 : ∃ x : {r : Cslib.BitString n //
                      (Finset.univ.filter fun j => r j = true).card = m},
                      (∀ j ∈ Qs, x.1 j = decide (j ∈ Tset)) ∧ x ∈ Qd := by
                    obtain ⟨x, hx1, hx2⟩ := hcond
                    exact ⟨x, fun j hj => hx1 j (Finset.mem_insert_of_mem hj), hx2⟩
                  simp only [hcond, ↓reduceIte] at hl
                  simp only [hcond0, ↓reduceIte]
                  omega
                · simp only [hcond, ↓reduceIte] at hl
                  split_ifs <;> omega
          | inr r₀ =>
            -- Data query: answer `false` (add `r₀` to `Qd`).
            have hl := ihl Qs (insert r₀ Qd) Tset hTsub hTle hinv fun z hz1 hz2 => by
              have hzr : z k = false := by
                have hk' : k = mMuxIdxEquiv n (Sum.inr r₀) := by rw [← hk, Equiv.apply_symm_apply]
                rw [hk']; exact hz2 r₀ (Finset.mem_insert_self _ _)
              simpa [Cslib.DecisionTree.eval_node, hzr] using
                hs z hz1 (fun r hr => hz2 r (Finset.mem_insert_of_mem hr))
            by_cases h1 : ∃ x : {r : Cslib.BitString n //
                (Finset.univ.filter fun j => r j = true).card = m},
                (∀ j ∈ Qs, x.1 j = decide (j ∈ Tset)) ∧ x ∈ insert r₀ Qd
            · simp only [h1, ↓reduceIte] at hl
              split_ifs <;> omega
            · have h2 : ¬ ∃ x : {r : Cslib.BitString n //
                  (Finset.univ.filter fun j => r j = true).card = m},
                  (∀ j ∈ Qs, x.1 j = decide (j ∈ Tset)) ∧ x ∈ Qd := fun ⟨x, hx1, hx2⟩ =>
                h1 ⟨x, hx1, Finset.mem_insert_of_mem hx2⟩
              simp only [h1, ↓reduceIte] at hl
              simp only [h2, ↓reduceIte]
              omega
      have h0 := hadv' t ∅ ∅ ∅ (Finset.empty_subset _) (by simp) (by simp) (fun z _ _ => ht z)
      split_ifs at h0 with hbad
      · rcases hbad with ⟨_, _, hx⟩; simp at hx
      · simpa using h0
  exact ⟨hD, hD ▸ (lem_monsame (mMuxFun n) (mMuxFun_isMonotone n)).1.2⟩

end Papers.arxiv_2507_00148
