module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xudong Wu, Guangxu Yang, Penghui Yao, "A
   Lifting Theorem for Hybrid Classical-Quantum Communication Complexity", arXiv:2511.17227,
   https://arxiv.org/abs/2511.17227. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17227.DecisionTreeRect
public import Papers.arxiv_2511_17227.DenseRectangleLower
public import Papers.arxiv_2511_17227.DegreeApproxDegree
public import Papers.arxiv_2511_17227.ReadOnceUpper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hybrid Classical-Quantum Communication Lifting and Trade-Off Theorems

Formalization of Section 5 (`contents/hybrid.tex`) and the main results (`contents/result.tex`) of
arXiv:2511.17227 under standard Lean axioms:
- **Theorem 5.1 (`thm:hybrid_lifting`)**: `hybrid_lifting` — any hybrid protocol `𝒫(c, q)`
  computing `f ∘ G^n` with error `0.1` (`n ≥ 2^21`, `b ≥ 20 log₂ n`) yields a deterministic
  decision tree `T` of depth `≤ 200 c / b` such that at every input `z`,
  `(1 / 200) · deg_{1/3}(f_{J, z}) · b ≤ q` (where `J = (T.queries z)ᶜ`);
- **Theorem 5.2 (`thm:classical_quantum_tradeoff`)**: `classical_quantum_tradeoff` and
  `classical_quantum_tradeoff_sum` — classical-quantum trade-offs in terms of `deg(f)` and
  `bs(f)`;
- **Corollary 5.3 (`coro:for_readonce`)**: `for_readonce_lower` and `for_readonce_upper` —
  nearly tight `Θ(√n · b)` hybrid complexity for every `n`-variable read-once formula;
- Unconditional non-degenerate joint non-vacuity witnesses on `n = 2^21`, `b = 420`.
-/

public section

namespace Papers.arxiv_2511_17227

open Cslib Cslib.BitString Finset

/-! ### Theorem 5.1: Lifting theorem for hybrid classical-quantum communication -/

/-- **Theorem 5.1 (`thm:hybrid_lifting`, `contents/hybrid.tex:7-11`)**: Let `n ≥ 2^21`,
`b ≥ 20 log₂ n`, and `f : {0, 1}^n → {±1}`. If a hybrid protocol `𝒫(c, q)` computes `f ∘ G^n`
with error `0.1`, then there exists a deterministic decision tree `T` of depth at most `200 c / b`
such that for every input `z ∈ {0, 1}^n`, letting `J = (T.queries z)ᶜ` be the set of unqueried
coordinates and `z_compl` the restriction of `z` to `Jᶜ`,
`(1 / 200) · deg_{1/3}(f_{J, z_compl}) · b ≤ q`. -/
theorem hybrid_lifting {n b c q : ℕ} (hn : 2 ^ 21 ≤ n)
    (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ))
    {f : BitString n → ℝ} (hf : IsSignValued f)
    {H : HybridProtocol (Fin n → BitString b) (Fin n → BitString b) c q}
    (hH : H.Computes (composedFun f) (1 / 10 : ℝ)) :
    ∃ T : DecisionTree (Fin n) Unit,
      (T.depth : ℝ) ≤ 200 * (c : ℝ) / (b : ℝ) ∧
      ∀ z : BitString n,
        (1 / 200 : ℝ) *
          (realApproxDegree (1 / 3 : ℝ)
            (restrictFromFull f (T.queries z)ᶜ (fun i => z i.1)) : ℝ) * (b : ℝ) ≤
          (q : ℝ) := by
  classical
  obtain ⟨T₀, hdepth₀, hT₀⟩ := construct_rectangle hn hb H.classical
  let T : DecisionTree (Fin n) Unit := T₀.map (fun _ => ())
  have hqueries_eq (z : BitString n) : T.queries z = T₀.queries z := by
    have hmap : ∀ (t : DecisionTree (Fin n)
        (BitString c × Finset (Fin n → BitString b) × Finset (Fin n → BitString b))),
        (t.map fun _ => ()).queries z = t.queries z := by
      intro t; induction t with
      | leaf _ => simp [DecisionTree.map, DecisionTree.queries_leaf]
      | node i t₀ t₁ ih₀ ih₁ =>
        simp only [DecisionTree.map, DecisionTree.queries_node]
        cases z i
        · simp [ih₀]
        · simp [ih₁]
    exact hmap T₀
  refine ⟨T, by simpa [T, DecisionTree.depth_map] using hdepth₀, fun z => ?_⟩
  rw [hqueries_eq z]
  have hspec := hT₀ z
  rcases hTev : T₀.eval z with ⟨m, U, V⟩
  rw [hTev] at hspec
  obtain ⟨hUsub, hVsub, hU, hV, hgad, hUdense, hVdense⟩ := hspec
  set J : Finset (Fin n) := (T₀.queries z)ᶜ
  -- Split `Fin n → BitString b` as `(J → BitString b) × (Jᶜ → BitString b)`.
  let splitJ : (Fin n → BitString b) ≃ (J → BitString b) × (↥Jᶜ → BitString b) :=
    { toFun := fun x => (fun i => x i.1, fun i => x i.1)
      invFun := fun p i =>
        if hi : i ∈ J then p.1 ⟨i, hi⟩ else p.2 ⟨i, Finset.mem_compl.mpr hi⟩
      left_inv := fun x => by
        funext i; by_cases hi : i ∈ J <;> simp [hi]
      right_inv := fun p => by
        ext i
        · simp [i.2]
        · simp [Finset.mem_compl.mp i.2] }
  let U' : Finset ((J → BitString b) × (↥Jᶜ → BitString b)) := U.map splitJ.toEmbedding
  let V' : Finset ((J → BitString b) × (↥Jᶜ → BitString b)) := V.map splitJ.toEmbedding
  have hU' : U'.Nonempty := hU.map
  have hV' : V'.Nonempty := hV.map
  have hmarg_eq (W : Finset (Fin n → BitString b)) (hW : W.Nonempty) :
      (FinDist.uniformOfFinset (W.map splitJ.toEmbedding) hW.map).map Prod.fst =
        unifOnCoord J W hW := by
    ext a
    rw [FinDist.map_prob, unifOnCoord_prob]
    simp only [FinDist.uniformOfFinset_prob, Finset.card_map]
    rw [Finset.sum_filter, ← Fintype.sum_equiv splitJ _ _ (fun _ => rfl)]
    have hcard_eq : (∑ x : Fin n → BitString b,
        if (splitJ x).1 = a then
          if splitJ x ∈ W.map splitJ.toEmbedding then (W.card : ℝ)⁻¹ else 0
        else 0) =
        ∑ _x ∈ W.filter (fun x => (fun i : J => x i.1) = a), (W.card : ℝ)⁻¹ := by
      rw [Finset.sum_filter, ← Finset.sum_subset (Finset.subset_univ W) (fun x _ hx => by
        simp [hx])]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hmem : splitJ x ∈ W.map splitJ.toEmbedding := by simp [hx]
      simp only [hmem, ↓reduceIte]
      rfl
    rw [hcard_eq, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hμX : ((FinDist.uniformOfFinset U' hU').map Prod.fst).IsDense (99 / 100 : ℝ) := by
    rw [hmarg_eq U hU]; exact hUdense
  have hμY : ((FinDist.uniformOfFinset V' hV').map Prod.fst).IsDense (99 / 100 : ℝ) := by
    rw [hmarg_eq V hV]; exact hVdense
  have hlift := lifting_on_rectangle (by omega : 32 ≤ n) hb J U' V' hU' hV' hμX hμY
    (hf.restrictFromFull J (fun i => z i.1))
  -- Embed `U' ↪ rectAliceFinset m` and `V' ↪ rectBobFinset m` via `splitJ.symm`.
  let ιU : ↥U' ↪ ↥(H.classical.rectAliceFinset m) :=
    ⟨fun u' => ⟨splitJ.symm u'.1, hUsub (by
      obtain ⟨x, hx, hxeq⟩ := Finset.mem_map.mp u'.2
      simpa [← hxeq] using hx)⟩,
     fun a b h => Subtype.ext (splitJ.symm.injective (congrArg Subtype.val h))⟩
  let ιV : ↥V' ↪ ↥(H.classical.rectBobFinset m) :=
    ⟨fun v' => ⟨splitJ.symm v'.1, hVsub (by
      obtain ⟨y, hy, hyeq⟩ := Finset.mem_map.mp v'.2
      simpa [← hyeq] using hy)⟩,
     fun a b h => Subtype.ext (splitJ.symm.injective (congrArg Subtype.val h))⟩
  have hfun_eq :
      (fun (u' : ↥U') (v' : ↥V') =>
        restrictFromFull f J (fun i => z i.1) (ipGadgetOn J u'.1.1 v'.1.1)) =
      (fun (u' : ↥U') (v' : ↥V') => composedFun f (ιU u').1 (ιV v').1) := by
    funext u' v'
    obtain ⟨x, hxU, hx⟩ := Finset.mem_map.mp u'.2
    obtain ⟨y, hyV, hy⟩ := Finset.mem_map.mp v'.2
    have hxu : (ιU u').1 = x := by
      change splitJ.symm u'.1 = x
      rw [← hx]; exact splitJ.symm_apply_apply x
    have hyv : (ιV v').1 = y := by
      change splitJ.symm v'.1 = y
      rw [← hy]; exact splitJ.symm_apply_apply y
    rw [hxu, hyv, composedFun_apply, restrictFromFull]
    congr 1
    funext i
    by_cases hi : i ∈ J
    · simp only [hi, ↓reduceDIte, ipGadgetOn_apply, ipGadgetAll_apply]
      have h1 : u'.1.1 ⟨i, hi⟩ = x i := by simp [← hx, splitJ]
      have h2 : v'.1.1 ⟨i, hi⟩ = y i := by simp [← hy, splitJ]
      rw [h1, h2]
    · simp only [hi, ↓reduceDIte, ipGadgetAll_apply]
      exact (hgad x hxU y hyV ⟨i, Finset.mem_compl.mpr hi⟩).symm
  have hqcc1 :
      QuantumProtocol.entangledQCC
        (fun (u' : ↥U') (v' : ↥V') =>
          restrictFromFull f J (fun i => z i.1) (ipGadgetOn J u'.1.1 v'.1.1)) (1 / 10 : ℝ) ≤
      QuantumProtocol.entangledQCC
        (fun (x : ↥(H.classical.rectAliceFinset m)) (y : ↥(H.classical.rectBobFinset m)) =>
          composedFun f x.1 y.1) (1 / 10 : ℝ) := by
    rw [hfun_eq]
    exact QuantumProtocol.entangledQCC_restrict_le
      (F := fun (x : ↥(H.classical.rectAliceFinset m)) (y : ↥(H.classical.rectBobFinset m)) =>
        composedFun f x.1 y.1) ιU ιV (by norm_num : (0 : ℝ) ≤ 1 / 10)
  have hqcc2 := HybridProtocol.qcc_on_rectangle hH m
  have hqcc :
      (QuantumProtocol.entangledQCC
        (fun (u' : ↥U') (v' : ↥V') =>
          restrictFromFull f J (fun i => z i.1) (ipGadgetOn J u'.1.1 v'.1.1)) (1 / 10 : ℝ) : ℝ) ≤
      (q : ℝ) := by
    exact_mod_cast hqcc1.trans hqcc2
  exact hlift.trans hqcc

/-! ### Adversary walk down a decision tree for entropic complexity measures -/

/-- Walking down any decision tree `T` using an entropic measure `C` produces an input
`z : BitString n` with `C(f) ≤ C(f_{J, z_compl}) + |T.queries z|` where `J = (T.queries z)ᶜ`. -/
private theorem exists_input_entropic_ge
    {C : ∀ {ι : Type} [DecidableEq ι] (J : Finset ι), ((J → Bool) → ℝ) → ℕ}
    (hC : IsEntropic C)
    (hC_equiv : ∀ {ι κ : Type} [DecidableEq ι] [DecidableEq κ] (J : Finset ι) (K : Finset κ)
      (e : ↥K ≃ ↥J) (g : (↥J → Bool) → ℝ), C K (fun x => g (x ∘ e.symm)) = C J g)
    {n : ℕ} {α : Type*} (f : BitString n → ℝ) (T : DecisionTree (Fin n) α) :
    ∃ z : BitString n,
      C (Finset.univ : Finset (Fin n)) (fun x => f fun i => x ⟨i, Finset.mem_univ i⟩) ≤
        C (T.queries z)ᶜ (restrictFromFull f (T.queries z)ᶜ (fun i => z i.1)) +
          (T.queries z).card := by
  have hC_eq : ∀ (A B : Finset (Fin n)) (_hAB : A = B) (z : BitString n),
      C Aᶜ (restrictFromFull f Aᶜ (fun i => z i.1)) =
        C Bᶜ (restrictFromFull f Bᶜ (fun i => z i.1)) := by
    rintro A _ rfl _; rfl
  -- Generalize over an already-fixed coordinate set `S` and assignment `z₀ : BitString n`.
  have hwalk : ∀ (t : DecisionTree (Fin n) α) (S : Finset (Fin n)) (z₀ : BitString n),
      ∃ z : BitString n,
        (∀ i ∈ S, z i = z₀ i) ∧
        C Sᶜ (restrictFromFull f Sᶜ (fun i => z₀ i.1)) ≤
          C (S ∪ t.queries z)ᶜ (restrictFromFull f (S ∪ t.queries z)ᶜ (fun i => z i.1)) +
            ((S ∪ t.queries z).card - S.card) := by
    intro t
    induction t with
    | leaf a =>
      intro S z₀
      refine ⟨z₀, fun _ _ => rfl, ?_⟩
      simp only [DecisionTree.queries_leaf]
      rw [hC_eq (S ∪ ∅) S (Finset.union_empty S)]
      simp
    | node i t₀ t₁ ih₀ ih₁ =>
      intro S z₀
      by_cases hiS : i ∈ S
      · -- Already fixed: follow `z₀ i`.
        cases hzi : z₀ i
        · obtain ⟨z, hagree, hle⟩ := ih₀ S z₀
          have hzi' : z i = false := (hagree i hiS).trans hzi
          refine ⟨z, hagree, ?_⟩
          have hq : S ∪ (DecisionTree.node i t₀ t₁).queries z = S ∪ t₀.queries z := by
            simp only [DecisionTree.queries_node, hzi', Bool.cond_false]
            ext j; simp only [Finset.mem_union, Finset.mem_insert]
            exact ⟨by rintro (hj | rfl | hj) <;> tauto, by tauto⟩
          rw [hC_eq _ _ hq, hq]
          exact hle
        · obtain ⟨z, hagree, hle⟩ := ih₁ S z₀
          have hzi' : z i = true := (hagree i hiS).trans hzi
          refine ⟨z, hagree, ?_⟩
          have hq : S ∪ (DecisionTree.node i t₀ t₁).queries z = S ∪ t₁.queries z := by
            simp only [DecisionTree.queries_node, hzi', Bool.cond_true]
            ext j; simp only [Finset.mem_union, Finset.mem_insert]
            exact ⟨by rintro (hj | rfl | hj) <;> tauto, by tauto⟩
          rw [hC_eq _ _ hq, hq]
          exact hle
      · -- Unfixed coordinate `i ∈ Sᶜ`: pick the bit `b` via `entropic_transitivity`.
        have hiC : i ∈ Sᶜ := Finset.mem_compl.mpr hiS
        obtain ⟨zbit, hb_sub⟩ := entropic_transitivity hC (Finset.erase_subset i Sᶜ)
          (restrictFromFull f Sᶜ (fun j => z₀ j.1))
        let b : Bool := zbit ⟨i, Finset.mem_sdiff.mpr ⟨hiC, Finset.notMem_erase i Sᶜ⟩⟩
        have hsub_eq : restrictSub (restrictFromFull f Sᶜ (fun j => z₀ j.1)) zbit =
            restrictOne i hiC (restrictFromFull f Sᶜ (fun j => z₀ j.1)) b := by
          funext x
          simp only [restrictSub, restrictOne_apply]
          congr 1
          funext j
          rcases j with ⟨j, hj⟩
          by_cases hji : j = i
          · subst hji; simp [b]
          · have hmem : j ∈ Sᶜ.erase i := Finset.mem_erase.mpr ⟨hji, hj⟩
            simp [hmem, hji]
        have hcard_one : Sᶜ.card - (Sᶜ.erase i).card = 1 := by
          have hpos : 0 < Sᶜ.card := Finset.card_pos.mpr ⟨i, hiC⟩
          rw [Finset.card_erase_of_mem hiC]; omega
        rw [hsub_eq, hcard_one] at hb_sub
        have hb : C Sᶜ (restrictFromFull f Sᶜ (fun j => z₀ j.1)) ≤
            C (Sᶜ.erase i) (restrictOne i hiC (restrictFromFull f Sᶜ (fun j => z₀ j.1)) b) + 1 :=
          hb_sub
        have herase : Sᶜ.erase i = (insert i S)ᶜ := by
          ext j; simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_insert]; tauto
        let z₁ : BitString n := Function.update z₀ i b
        have hreq : C (Sᶜ.erase i) (restrictOne i hiC (restrictFromFull f Sᶜ (fun j => z₀ j.1)) b) =
            C (insert i S)ᶜ (restrictFromFull f (insert i S)ᶜ (fun j => z₁ j.1)) := by
          let e : ↥((insert i S)ᶜ) ≃ ↥(Sᶜ.erase i) :=
            { toFun := fun j => ⟨j.1, herase.symm ▸ j.2⟩
              invFun := fun j => ⟨j.1, herase ▸ j.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          have hfun : (fun x : ↥((insert i S)ᶜ) → Bool =>
              restrictOne i hiC (restrictFromFull f Sᶜ (fun j => z₀ j.1)) b (x ∘ e.symm)) =
              restrictFromFull f (insert i S)ᶜ (fun j => z₁ j.1) := by
            funext x
            simp only [restrictOne_apply, restrictFromFull]
            congr 1
            funext j
            by_cases hji : j = i
            · subst hji
              simp [hiC, z₁]
            · by_cases hjS : j ∈ S
              · have h1 : j ∉ Sᶜ := by simp [hjS]
                simp [h1, z₁, hji]
              · have h1 : j ∈ Sᶜ := Finset.mem_compl.mpr hjS
                simp [h1, hji, e]
          rw [← hfun]
          exact (hC_equiv (Sᶜ.erase i) (insert i S)ᶜ e _).symm
        rw [hreq] at hb
        have hstep : ∀ (t' : DecisionTree (Fin n) α)
            (ih' : ∀ (S' : Finset (Fin n)) (z' : BitString n), ∃ z : BitString n,
              (∀ j ∈ S', z j = z' j) ∧
              C S'ᶜ (restrictFromFull f S'ᶜ (fun j => z' j.1)) ≤
                C (S' ∪ t'.queries z)ᶜ (restrictFromFull f (S' ∪ t'.queries z)ᶜ (fun j => z j.1)) +
                  ((S' ∪ t'.queries z).card - S'.card)),
            ∃ z : BitString n,
              (∀ j ∈ S, z j = z₀ j) ∧ z i = b ∧
              C Sᶜ (restrictFromFull f Sᶜ (fun j => z₀ j.1)) ≤
                C (S ∪ insert i (t'.queries z))ᶜ
                  (restrictFromFull f (S ∪ insert i (t'.queries z))ᶜ (fun j => z j.1)) +
                  ((S ∪ insert i (t'.queries z)).card - S.card) := by
          intro t' ih'
          obtain ⟨z, hagree, hle⟩ := ih' (insert i S) z₁
          have hzi : z i = b := by
            simpa [z₁] using hagree i (Finset.mem_insert_self i S)
          have hagreeS : ∀ j ∈ S, z j = z₀ j := fun j hj => by
            have hji : j ≠ i := fun h => hiS (h ▸ hj)
            simpa [z₁, hji] using hagree j (Finset.mem_insert_of_mem hj)
          have hunion : insert i S ∪ t'.queries z = S ∪ insert i (t'.queries z) := by
            ext j; simp only [Finset.mem_union, Finset.mem_insert]; tauto
          have hsub : insert i S ⊆ insert i S ∪ t'.queries z := Finset.subset_union_left
          have hcard_le : (insert i S).card ≤ (insert i S ∪ t'.queries z).card :=
            Finset.card_le_card hsub
          have hcard_ins : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hiS
          refine ⟨z, hagreeS, hzi, ?_⟩
          rw [hunion] at hle hcard_le
          omega
        cases hb_val : b
        · obtain ⟨z, hagree, hzi, hle⟩ := hstep t₀ ih₀
          have hq : S ∪ (DecisionTree.node i t₀ t₁).queries z = S ∪ insert i (t₀.queries z) := by
            simp [DecisionTree.queries_node, hzi.trans hb_val]
          refine ⟨z, hagree, ?_⟩
          rw [hC_eq _ _ hq, hq]
          exact hle
        · obtain ⟨z, hagree, hzi, hle⟩ := hstep t₁ ih₁
          have hq : S ∪ (DecisionTree.node i t₀ t₁).queries z = S ∪ insert i (t₁.queries z) := by
            simp [DecisionTree.queries_node, hzi.trans hb_val]
          refine ⟨z, hagree, ?_⟩
          rw [hC_eq _ _ hq, hq]
          exact hle
  obtain ⟨z, -, hle⟩ := hwalk T ∅ (fun _ => false)
  rw [hC_eq _ _ (Finset.empty_union _), Finset.empty_union, Finset.card_empty, Nat.sub_zero] at hle
  have htop : C (∅ : Finset (Fin n))ᶜ (restrictFromFull f ∅ᶜ (fun _ => false)) =
      C (Finset.univ : Finset (Fin n)) (fun x => f fun i => x ⟨i, Finset.mem_univ i⟩) := by
    let e : ↥(Finset.univ : Finset (Fin n)) ≃ ↥((∅ : Finset (Fin n))ᶜ) :=
      { toFun := fun i => ⟨i.1, by simp⟩
        invFun := fun i => ⟨i.1, Finset.mem_univ _⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hfun : (fun x : ↥(Finset.univ : Finset (Fin n)) → Bool =>
        restrictFromFull f ∅ᶜ (fun _ => false) (x ∘ e.symm)) =
        fun x => f fun i => x ⟨i, Finset.mem_univ i⟩ := by
      funext x; simp [restrictFromFull, e]
    rw [← hfun]
    exact (hC_equiv ∅ᶜ Finset.univ e _).symm
  exact ⟨z, htop ▸ hle⟩

private theorem card_queries_le_depth {ι α : Type*} [DecidableEq ι] (t : DecisionTree ι α)
    (x : ι → Bool) : (t.queries x).card ≤ t.depth := by
  induction t with
  | leaf _ => simp [DecisionTree.queries_leaf, DecisionTree.depth_leaf]
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.queries_node, DecisionTree.depth_node]
    have h1 := Finset.card_insert_le i ((cond (x i) t₁ t₀).queries x)
    cases hxi : x i
    · simp only [hxi, Bool.cond_false] at h1 ⊢; omega
    · simp only [hxi, Bool.cond_true] at h1 ⊢; omega

/-! ### Theorem 5.2: Classical-quantum trade-off (`thm:classical_quantum_tradeoff`) -/

/-- **Theorem 5.2 (`thm:classical_quantum_tradeoff`, `contents/hybrid.tex:31-39`)**: Let
`n ≥ 2^21`, `b ≥ 20 log₂ n`, and `f : {0, 1}^n → {±1}`. If a hybrid protocol `𝒫(c, q)` computes
`f ∘ G^n` with error `0.1`, then:
1. if `c ≤ deg(f) · b / 300`, then `(1 / 200) · √(deg(f) / 12) · b ≤ q`;
2. if `c ≤ bs(f) · b / 300`, then `(1 / 200) · √(bs(f) / 9) · b ≤ q`. -/
theorem classical_quantum_tradeoff {n b c q : ℕ} (hn : 2 ^ 21 ≤ n)
    (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ))
    {f : BitString n → ℝ} (hf : IsSignValued f)
    {H : HybridProtocol (Fin n → BitString b) (Fin n → BitString b) c q}
    (hH : H.Computes (composedFun f) (1 / 10 : ℝ)) :
    ((c : ℝ) ≤ (realDegree f : ℝ) * (b : ℝ) / 300 →
      (1 / 200 : ℝ) * √((realDegree f : ℝ) / 12) * (b : ℝ) ≤ (q : ℝ)) ∧
    ((c : ℝ) ≤ (realBlockSensitivity f : ℝ) * (b : ℝ) / 300 →
      (1 / 200 : ℝ) * √((realBlockSensitivity f : ℝ) / 9) * (b : ℝ) ≤ (q : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have hlog21 : (21 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
      have : (2 : ℝ) ^ (21 : ℝ) = ((2 ^ 21 : ℕ) : ℝ) := by norm_num
      have hn_big : ((2 ^ 21 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    linarith
  obtain ⟨T, hdepth, hlift⟩ := hybrid_lifting hn hb hf hH
  let eUniv : ↥(Finset.univ : Finset (Fin n)) ≃ Fin n :=
    { toFun := Subtype.val
      invFun := fun i => ⟨i, Finset.mem_univ i⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  constructor
  · -- Degree branch (`deg_is_entropic` + `[ABKRT21, Theorem 4]`).
    intro hc
    obtain ⟨z, hz⟩ := exists_input_entropic_ge deg_is_entropic
      (fun _ _ e g => realDegree_comp_equiv e g) f T
    have hdeg_univ :
        realDegree (fun x : ↥(Finset.univ : Finset (Fin n)) → Bool =>
          f fun i => x ⟨i, Finset.mem_univ i⟩) = realDegree f :=
      realDegree_comp_equiv eUniv f
    rw [hdeg_univ] at hz
    have hq_le_depth : ((T.queries z).card : ℝ) ≤ (T.depth : ℝ) :=
      Nat.cast_le.mpr (card_queries_le_depth T z)
    have h200 : (200 * (c : ℝ) / (b : ℝ)) ≤ (2 / 3 : ℝ) * (realDegree f : ℝ) := by
      rw [div_le_iff₀ hb_pos]; linarith
    have hdeg_rest : (realDegree f : ℝ) / 3 ≤
        (realDegree (restrictFromFull f (T.queries z)ᶜ (fun i => z i.1)) : ℝ) := by
      have hzR : (realDegree f : ℝ) ≤
          (realDegree (restrictFromFull f (T.queries z)ᶜ (fun i => z i.1)) : ℝ) +
            ((T.queries z).card : ℝ) := by exact_mod_cast hz
      linarith
    have habkrt : (realDegree (restrictFromFull f (T.queries z)ᶜ (fun i => z i.1)) : ℝ) ≤
        4 * (realApproxDegree (1 / 3 : ℝ)
          (restrictFromFull f (T.queries z)ᶜ (fun i => z i.1)) : ℝ) ^ 2 := by
      exact_mod_cast realDegree_le_four_mul_realApproxDegree_sq
        (hf.restrictFromFull (T.queries z)ᶜ (fun i => z i.1))
    have hsqrt_le : √((realDegree f : ℝ) / 12) ≤
        (realApproxDegree (1 / 3 : ℝ)
          (restrictFromFull f (T.queries z)ᶜ (fun i => z i.1)) : ℝ) := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
      linarith
    have hmul : (1 / 200 : ℝ) * √((realDegree f : ℝ) / 12) * (b : ℝ) ≤
        (1 / 200 : ℝ) * (realApproxDegree (1 / 3 : ℝ)
          (restrictFromFull f (T.queries z)ᶜ (fun i => z i.1)) : ℝ) * (b : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 1 / 200)
      exact mul_le_mul_of_nonneg_right this hb_pos.le
    exact hmul.trans (hlift z)
  · -- Block sensitivity branch (`bs_is_entropic` + `[NS94, Lemma 3.8]`).
    intro hc
    obtain ⟨z, hz⟩ := exists_input_entropic_ge bs_is_entropic
      (fun _ _ e g => realBlockSensitivity_comp_equiv e g) f T
    have hbs_univ :
        realBlockSensitivity (fun x : ↥(Finset.univ : Finset (Fin n)) → Bool =>
          f fun i => x ⟨i, Finset.mem_univ i⟩) = realBlockSensitivity f :=
      realBlockSensitivity_comp_equiv eUniv f
    rw [hbs_univ] at hz
    have hq_le_depth : ((T.queries z).card : ℝ) ≤ (T.depth : ℝ) :=
      Nat.cast_le.mpr (card_queries_le_depth T z)
    have h200 : (200 * (c : ℝ) / (b : ℝ)) ≤ (2 / 3 : ℝ) * (realBlockSensitivity f : ℝ) := by
      rw [div_le_iff₀ hb_pos]; linarith
    have hbs_rest : (realBlockSensitivity f : ℝ) / 3 ≤
        (realBlockSensitivity (restrictFromFull f (T.queries z)ᶜ (fun i => z i.1)) : ℝ) := by
      have hzR : (realBlockSensitivity f : ℝ) ≤
          (realBlockSensitivity (restrictFromFull f (T.queries z)ᶜ (fun i => z i.1)) : ℝ) +
            ((T.queries z).card : ℝ) := by exact_mod_cast hz
      linarith
    have hns : (realBlockSensitivity (restrictFromFull f (T.queries z)ᶜ (fun i => z i.1)) : ℝ) ≤
        3 * (realApproxDegree (1 / 3 : ℝ)
          (restrictFromFull f (T.queries z)ᶜ (fun i => z i.1)) : ℝ) ^ 2 := by
      exact_mod_cast realBlockSensitivity_le_three_mul_realApproxDegree_sq
        (hf.restrictFromFull (T.queries z)ᶜ (fun i => z i.1))
    have hsqrt_le : √((realBlockSensitivity f : ℝ) / 9) ≤
        (realApproxDegree (1 / 3 : ℝ)
          (restrictFromFull f (T.queries z)ᶜ (fun i => z i.1)) : ℝ) := by
      rw [Real.sqrt_le_left (Nat.cast_nonneg _)]
      linarith
    have hmul : (1 / 200 : ℝ) * √((realBlockSensitivity f : ℝ) / 9) * (b : ℝ) ≤
        (1 / 200 : ℝ) * (realApproxDegree (1 / 3 : ℝ)
          (restrictFromFull f (T.queries z)ᶜ (fun i => z i.1)) : ℝ) * (b : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsqrt_le (by norm_num : (0 : ℝ) ≤ 1 / 200)
      exact mul_le_mul_of_nonneg_right this hb_pos.le
    exact hmul.trans (hlift z)

/-- **Unified `c + q²` trade-off (`contents/result.tex:14-17`)**: unconditionally (for any `c, q`),
`max{deg(f), bs(f)} · b ≤ 300 · c + 480000 · q² / b`, and hence
`max{deg(f), bs(f)} · b ≤ 300 · c + 480000 · q²`. -/
theorem classical_quantum_tradeoff_sum {n b c q : ℕ} (hn : 2 ^ 21 ≤ n)
    (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ))
    {f : BitString n → ℝ} (hf : IsSignValued f)
    {H : HybridProtocol (Fin n → BitString b) (Fin n → BitString b) c q}
    (hH : H.Computes (composedFun f) (1 / 10 : ℝ)) :
    max (realDegree f : ℝ) (realBlockSensitivity f : ℝ) * (b : ℝ) ≤
      300 * (c : ℝ) + 480000 * (q : ℝ) ^ 2 / (b : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have hlog21 : (21 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
      have : (2 : ℝ) ^ (21 : ℝ) = ((2 ^ 21 : ℕ) : ℝ) := by norm_num
      have hn_big : ((2 ^ 21 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    linarith
  obtain ⟨hdeg_tr, hbs_tr⟩ := classical_quantum_tradeoff hn hb hf hH
  rw [max_mul_of_nonneg _ _ hb_pos.le, max_le_iff]
  constructor
  · by_cases hc : (c : ℝ) ≤ (realDegree f : ℝ) * (b : ℝ) / 300
    · have hq := hdeg_tr hc
      have hsq : ((1 / 200 : ℝ) * √((realDegree f : ℝ) / 12) * (b : ℝ)) ^ 2 ≤ (q : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq 2
      have hsimp : ((1 / 200 : ℝ) * √((realDegree f : ℝ) / 12) * (b : ℝ)) ^ 2 =
          (realDegree f : ℝ) * (b : ℝ) ^ 2 / 480000 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hsimp] at hsq
      have hdiv : (realDegree f : ℝ) * (b : ℝ) ≤ 480000 * (q : ℝ) ^ 2 / (b : ℝ) := by
        rw [le_div_iff₀ hb_pos]; nlinarith
      linarith [show (0 : ℝ) ≤ 300 * (c : ℝ) by positivity]
    · push Not at hc
      linarith [show (0 : ℝ) ≤ 480000 * (q : ℝ) ^ 2 / (b : ℝ) by positivity]
  · by_cases hc : (c : ℝ) ≤ (realBlockSensitivity f : ℝ) * (b : ℝ) / 300
    · have hq := hbs_tr hc
      have hsq : ((1 / 200 : ℝ) * √((realBlockSensitivity f : ℝ) / 9) * (b : ℝ)) ^ 2 ≤
          (q : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq 2
      have hsimp : ((1 / 200 : ℝ) * √((realBlockSensitivity f : ℝ) / 9) * (b : ℝ)) ^ 2 =
          (realBlockSensitivity f : ℝ) * (b : ℝ) ^ 2 / 360000 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
      rw [hsimp] at hsq
      have hdiv : (realBlockSensitivity f : ℝ) * (b : ℝ) ≤ 480000 * (q : ℝ) ^ 2 / (b : ℝ) := by
        rw [le_div_iff₀ hb_pos]; nlinarith
      linarith [show (0 : ℝ) ≤ 300 * (c : ℝ) by positivity]
    · push Not at hc
      linarith [show (0 : ℝ) ≤ 480000 * (q : ℝ) ^ 2 / (b : ℝ) by positivity]

/-! ### Corollary 5.3: Nearly tight bound for read-once formulas (`coro:for_readonce`) -/

/-- **Corollary 5.3 (`coro:for_readonce`, lower bound, `contents/hybrid.tex:66-74`)**: For any
read-once formula `F` on `n ≥ 2^21` bits with `b ≥ 20 log₂ n`, if a hybrid protocol `𝒫(c, q)`
computes `F.evalSign ∘ G^n` with error `0.1` and `c ≤ n b / 300`, then
`(1 / 200) · √(n / 12) · b ≤ q`. -/
theorem for_readonce_lower {n b c q : ℕ} (hn : 2 ^ 21 ≤ n)
    (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ))
    (F : ReadOnceFormula n)
    {H : HybridProtocol (Fin n → BitString b) (Fin n → BitString b) c q}
    (hH : H.Computes (composedFun F.evalSign) (1 / 10 : ℝ))
    (hc : (c : ℝ) ≤ (n : ℝ) * (b : ℝ) / 300) :
    (1 / 200 : ℝ) * √((n : ℝ) / 12) * (b : ℝ) ≤ (q : ℝ) := by
  have hdeg := readOnce_degree_eq F
  have htr := (classical_quantum_tradeoff hn hb F.evalSign_isSignValued hH).1
  rw [hdeg] at htr
  exact htr hc

/-- **Corollary 5.3 (`coro:for_readonce`, upper bound, `contents/hybrid.tex:76-78`)**: For any
read-once formula `F` on `n ≥ 2` bits with `b ≥ 20 log₂ n`, there exists a `0`-classical-bit hybrid
protocol `𝒫(0, q)` computing `F.evalSign ∘ G^n` with error `0.1` and `q ≤ 150 · √n · b`. -/
theorem for_readonce_upper {n b : ℕ} (hn : 2 ≤ n)
    (hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ)) (F : ReadOnceFormula n) :
    ∃ (q : ℕ) (H : HybridProtocol (Fin n → BitString b) (Fin n → BitString b) 0 q),
      (q : ℝ) ≤ 150 * √(n : ℝ) * (b : ℝ) ∧
      H.Computes (composedFun F.evalSign) (1 / 10 : ℝ) :=
  exists_readOnce_hybrid_upper hn hb F

/-! ### Unconditional non-degenerate joint non-vacuity witnesses -/

/-- Explicit read-once conjunction tree `x_0 ∧ x_1 ∧ ... ∧ x_{k-1}` on `Fin n` (`1 ≤ k ≤ n`). -/
private def andChainTree (n : ℕ) : (k : ℕ) → 1 ≤ k → k ≤ n → ReadOnceTree (Fin n)
  | 0, hk, _ => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _, hn => .var ⟨0, hn⟩
  | k + 2, _, hn => .and (andChainTree n (k + 1) (by omega) (by omega)) (.var ⟨k + 1, hn⟩)

private theorem andChainTree_vars_mem (n : ℕ) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (i : Fin n),
      i ∈ (andChainTree n k hk1 hkn).vars ↔ i.1 < k
  | 0, hk, _, _ => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _, _, i => by
    simp only [andChainTree, ReadOnceTree.vars, List.mem_singleton]
    exact ⟨fun h => by subst h; simp, fun h => Fin.ext (by simp; omega)⟩
  | k + 2, _, hkn, i => by
    simp only [andChainTree, ReadOnceTree.vars, List.mem_append, List.mem_singleton,
      andChainTree_vars_mem n (k + 1) (by omega) (by omega)]
    constructor
    · rintro (h | rfl)
      · omega
      · simp
    · intro h
      by_cases hi : i.1 = k + 1
      · exact Or.inr (Fin.ext hi)
      · exact Or.inl (by omega)

private theorem andChainTree_vars_nodup (n : ℕ) :
    ∀ (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n), (andChainTree n k hk1 hkn).vars.Nodup
  | 0, hk, _ => (Nat.not_succ_le_zero 0 hk).elim
  | 1, _, _ => by simp [andChainTree, ReadOnceTree.vars]
  | k + 2, _, hkn => by
    simp only [andChainTree, ReadOnceTree.vars, List.nodup_append, List.nodup_singleton, true_and,
      List.mem_singleton]
    refine ⟨andChainTree_vars_nodup n (k + 1) (by omega) (by omega), fun a ha b hb => ?_⟩
    subst hb
    have hlt := (andChainTree_vars_mem n (k + 1) (by omega) (by omega) a).mp ha
    intro h; subst h; simp at hlt

/-- Concrete `n`-variable read-once conjunction formula `x_0 ∧ x_1 ∧ ... ∧ x_{n-1}` (`n ≥ 1`). -/
def andChainFormula (n : ℕ) (hn : 1 ≤ n) : ReadOnceFormula n where
  tree := andChainTree n n hn le_rfl
  nodup := andChainTree_vars_nodup n n hn le_rfl
  mem_all i := (andChainTree_vars_mem n n hn le_rfl i).mpr i.2

/-- **Unconditional non-degenerate joint non-vacuity witness** for `hybrid_lifting`,
`classical_quantum_tradeoff`, `for_readonce_lower`, and `for_readonce_upper` at the genuine
parameter regime `n = 2^21`, `b = 420` (`20 log₂ n = 420`) on the `2^21`-variable read-once
formula `AND_{2^21}` with a genuine `0`-classical-bit, `O(√n · b)`-qubit hybrid protocol. -/
theorem joint_nonvacuity_hybrid_lifting :
    let n : ℕ := 2 ^ 21
    let b : ℕ := 420
    let F : ReadOnceFormula n := andChainFormula n (by omega)
    ∃ (c q : ℕ) (H : HybridProtocol (Fin n → BitString b) (Fin n → BitString b) c q),
      2 ^ 21 ≤ n ∧
      20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ) ∧
      IsSignValued F.evalSign ∧
      H.Computes (composedFun F.evalSign) (1 / 10 : ℝ) ∧
      (c : ℝ) ≤ (n : ℝ) * (b : ℝ) / 300 ∧
      (1 / 200 : ℝ) * √((n : ℝ) / 12) * (b : ℝ) ≤ (q : ℝ) ∧
      (q : ℝ) ≤ 150 * √(n : ℝ) * (b : ℝ) := by
  intro n b F
  have hb : 20 * Real.logb 2 (n : ℝ) ≤ (b : ℝ) := by
    have hcast : (n : ℝ) = (2 : ℝ) ^ (21 : ℕ) := by norm_num [n]
    rw [hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
    norm_num [b]
  obtain ⟨q, H, hq_up, hH⟩ := for_readonce_upper (by omega : 2 ≤ n) hb F
  have hc : ((0 : ℕ) : ℝ) ≤ (n : ℝ) * (b : ℝ) / 300 := by simp only [Nat.cast_zero]; positivity
  have hq_lo := for_readonce_lower (le_refl n) hb F hH hc
  exact ⟨0, q, H, le_refl n, hb, F.evalSign_isSignValued, hH, hc, hq_lo, hq_up⟩

end Papers.arxiv_2511_17227
