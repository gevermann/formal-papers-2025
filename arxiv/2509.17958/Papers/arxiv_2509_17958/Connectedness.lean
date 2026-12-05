module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edyta Bartnicka, "Tops of graphs of projective codes", arXiv:2509.17958 (v1),
https://arxiv.org/abs/2509.17958v1. Original paper copyright (c) 2025 Edyta Bartnicka, licensed
under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2509_17958.DualHyperplane

/-!
# Connectedness of Projective Code Graphs

This module proves that over any finite field $F$ of cardinality $q \ge \binom{n}{2}$ with
$2 \le k \le n$, the set $\Pi(n, k)_q$ of $k$-dimensional projective linear codes in $F^n$ is
nonempty and the induced projective code graph $\Pi[n, k]_q$ (`projCodeGraph`) is connected under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2509_17958.nonempty_projCodes_of_choose_two_le`
* `Papers.arxiv_2509_17958.preconnected_projCodeGraph`
* `Papers.arxiv_2509_17958.connected_projCodeGraph`

## Source correspondence

Formalizes the connectedness theorem for $\Pi[n, k]_q$ when $q \ge \binom{n}{2}$ stated in
Section 2 (line 79, citing `[KP3, Theorem 1]`) of `Tops_of_graphs_of_projective_codes.tex`
(`arXiv:2509.17958v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_17958

open Grassmannian Matrix TauCeti TauCeti.LinearCode

section LinearHelpers

variable {F : Type*} [Field F]

private lemma finrank_sup_span_singleton {V : Type*} [AddCommGroup V] [Module F V]
    {H : Submodule F V} [FiniteDimensional F H] {v : V} (hv : v ∉ H) :
    Module.finrank F ↥(H ⊔ F ∙ v) = Module.finrank F H + 1 := by
  have hv0 : v ≠ 0 := fun h ↦ hv (h ▸ H.zero_mem)
  have hinf : H ⊓ (F ∙ v) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rcases Submodule.mem_span_singleton.mp hx.2 with ⟨c, rfl⟩
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · exact (hv (by simpa [smul_smul, inv_mul_cancel₀ hc] using H.smul_mem c⁻¹ hx.1)).elim
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq H (F ∙ v)
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at hadd
  exact hadd

private lemma vecMulLinear_inj {ρ ι : Type*} [Fintype ρ] {G : Matrix ρ ι F}
    (hli : LinearIndependent F G.row) : Function.Injective G.vecMulLinear := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro a ha
  rw [LinearMap.mem_ker, Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum] at ha
  exact funext (Fintype.linearIndependent_iff.mp hli a ha)

end LinearHelpers

section Connectedness

variable {F : Type*} [Field F] [Fintype F]

/-- Over a finite field $F$ with $2 \le k \le n$ and $\binom{n}{2} \le |F|$, there exists at least
one $k$-dimensional projective linear code in $F^n$. -/
theorem nonempty_projCodes_of_choose_two_le {n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hq : n.choose 2 ≤ Fintype.card F) :
    (projCodes F n k).Nonempty := by
  classical
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hn_le : n ≤ Fintype.card F + 1 := by
    rcases lt_or_ge n 3 with hn3 | hn3
    · omega
    · have hch : n ≤ n.choose 2 := by
        rw [Nat.choose_two_right]
        exact (Nat.le_div_iff_mul_le zero_lt_two).mpr (Nat.mul_le_mul_left n (by omega))
      omega
  let nzSet : Finset F := (Finset.univ : Finset F).erase 0
  have hcard_nz : Fintype.card nzSet = Fintype.card F - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  let castEmb : Fin (n - k) ↪ Fin (Fintype.card nzSet) :=
    ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
  let emb : Fin (n - k) ↪ nzSet :=
    castEmb.trans (Fintype.equivFin nzSet).symm.toEmbedding
  have hemb_ne (u : Fin (n - k)) : (emb u : F) ≠ 0 :=
    (Finset.mem_erase.mp (emb u).2).1
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁]
  let colVec (j : Fin n) : Fin k → F :=
    if hj : j.val < k then Pi.single ⟨j.val, hj⟩ 1
    else Pi.single i₀ 1 + Pi.single i₁ (emb ⟨j.val - k, by omega⟩ : F)
  let G : Matrix (Fin k) (Fin n) F := Matrix.of fun r j ↦ colVec j r
  have hG_col (j : Fin n) : G.col j = colVec j := rfl
  have hli : LinearIndependent F G.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha b
    let jb : Fin n := ⟨b.val, b.isLt.trans_le hkn⟩
    have heval := congr_fun ha jb
    rw [Finset.sum_apply, Pi.zero_apply] at heval
    have hsum : (∑ x : Fin k, (a x • G.row x) jb) = a b := by
      rw [Finset.sum_eq_single b]
      · simp [G, colVec, jb, b.isLt]
      · intro x _ hxb
        have hbx : (⟨b.val, b.isLt⟩ : Fin k) ≠ x := hxb.symm
        simp [G, colVec, jb, b.isLt, Pi.single_eq_of_ne' hbx]
      · simp
    rwa [hsum] at heval
  have hcol_ne (j : Fin n) : G.col j ≠ 0 := by
    rw [hG_col]
    by_cases hj : j.val < k
    · intro h0
      have h1 := congr_fun h0 ⟨j.val, hj⟩
      simp [colVec, hj] at h1
    · intro h0
      have h1 := congr_fun h0 i₀
      simp [colVec, hj, Pi.single_eq_of_ne hi₀₁] at h1
  have hcol_nprop (j₁ j₂ : Fin n) (hj12 : j₁ ≠ j₂) (a : F) : G.col j₁ ≠ a • G.col j₂ := by
    intro hprop
    have ha0 : a ≠ 0 := fun h0 ↦ hcol_ne j₁ (by simpa [h0] using hprop)
    rw [hG_col, hG_col] at hprop
    by_cases h₁ : j₁.val < k <;> by_cases h₂ : j₂.val < k
    · have hne_idx : (⟨j₁.val, h₁⟩ : Fin k) ≠ ⟨j₂.val, h₂⟩ :=
        fun h ↦ hj12 (Fin.ext (congr_arg (Fin.val : Fin k → ℕ) h))
      have heval := congr_fun hprop ⟨j₁.val, h₁⟩
      simp [colVec, h₁, h₂, Pi.single_eq_of_ne hne_idx] at heval
    · by_cases hji₀ : (⟨j₁.val, h₁⟩ : Fin k) = i₀
      · have heval₁ := congr_fun hprop i₁
        have hne1 : i₁ ≠ ⟨j₁.val, h₁⟩ := hji₀ ▸ hi₀₁.symm
        simp only [colVec, h₁, h₂, ↓reduceDIte, Pi.smul_apply, Pi.add_apply,
          Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hi₀₁.symm, Pi.single_eq_same, zero_add,
          smul_eq_mul] at heval₁
        exact mul_ne_zero ha0 (hemb_ne ⟨j₂.val - k, by omega⟩) heval₁.symm
      · have heval₀ := congr_fun hprop i₀
        have hne0 : i₀ ≠ ⟨j₁.val, h₁⟩ := Ne.symm hji₀
        simp only [colVec, h₁, h₂, ↓reduceDIte, Pi.smul_apply, Pi.add_apply,
          Pi.single_eq_of_ne hne0, Pi.single_eq_same, Pi.single_eq_of_ne hi₀₁, add_zero,
          smul_eq_mul, mul_one] at heval₀
        exact ha0 heval₀.symm
    · by_cases hji₀ : (⟨j₂.val, h₂⟩ : Fin k) = i₀
      · have heval₁ := congr_fun hprop i₁
        have hne1 : i₁ ≠ ⟨j₂.val, h₂⟩ := hji₀ ▸ hi₀₁.symm
        simp only [colVec, h₁, h₂, ↓reduceDIte, Pi.smul_apply, Pi.add_apply,
          Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hi₀₁.symm, Pi.single_eq_same, zero_add,
          smul_eq_mul, mul_zero] at heval₁
        exact hemb_ne ⟨j₁.val - k, by omega⟩ heval₁
      · have heval₀ := congr_fun hprop i₀
        have hne0 : i₀ ≠ ⟨j₂.val, h₂⟩ := Ne.symm hji₀
        simp only [colVec, h₁, h₂, ↓reduceDIte, Pi.smul_apply, Pi.add_apply,
          Pi.single_eq_of_ne hne0, Pi.single_eq_same, Pi.single_eq_of_ne hi₀₁, add_zero,
          smul_eq_mul, mul_zero] at heval₀
        exact one_ne_zero heval₀
    · have heval₀ := congr_fun hprop i₀
      simp only [colVec, h₁, h₂, ↓reduceDIte, Pi.smul_apply, Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hi₀₁, add_zero, smul_eq_mul, mul_one] at heval₀
      have heval₁ := congr_fun hprop i₁
      simp only [colVec, h₁, h₂, ↓reduceDIte, Pi.smul_apply, Pi.add_apply,
        Pi.single_eq_of_ne hi₀₁.symm, Pi.single_eq_same, zero_add, smul_eq_mul, ← heval₀,
        one_mul] at heval₁
      have hemb := emb.injective (Subtype.ext heval₁)
      have hsub : j₁.val - k = j₂.val - k := congr_arg Fin.val hemb
      exact hj12 (Fin.ext (by omega))
  have hdim : Module.finrank F G.generatedBy = k := by
    rw [← card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
      (Matrix.isGeneratorMatrix_generatedBy G) hli, Fintype.card_fin]
  refine ⟨⟨G.generatedBy, inferInstance, hdim⟩, mem_projCodes_iff.mpr ?_⟩
  exact (isProjective_iff_col_ne_zero (Matrix.isGeneratorMatrix_generatedBy G)).mpr
    ⟨hcol_ne, hcol_nprop⟩

private lemma exists_codeword_notMem_and_pair_nonzero {n k : ℕ}
    (hk : 2 ≤ k) (hq : n.choose 2 ≤ Fintype.card F)
    (C₁ C₂ : projCodes F n k)
    (hr : Module.finrank F ↥(C₁.1.submodule ⊓ C₂.1.submodule) ≤ k - 2) :
    ∃ v ∈ C₂.1.submodule, v ∉ C₁.1.submodule ∧
      ∀ i j : Fin n, i ≠ j → ¬ (v i = 0 ∧ v j = 0) := by
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let pairs : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
  have hpairs_card : pairs.card = n.choose 2 := by simp [pairs]
  let A₀ : Submodule F C₂.1.submodule :=
    (C₁.1.submodule ⊓ C₂.1.submodule).comap C₂.1.submodule.subtype
  have hdimA₀ : Module.finrank F A₀ ≤ k - 2 := by
    rwa [(Submodule.comapSubtypeEquivOfLe (inf_le_right :
      C₁.1.submodule ⊓ C₂.1.submodule ≤ C₂.1.submodule)).finrank_eq]
  let H (t : Finset (Fin n)) : Submodule F C₂.1.submodule :=
    { carrier := {x | ∀ i ∈ t, (x : Fin n → F) i = 0}
      add_mem' := fun hx hy i hi ↦ by simp [hx i hi, hy i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ hx i hi ↦ by simp [hx i hi] }
  have hdimH (t : Finset (Fin n)) (ht : t ∈ pairs) : Module.finrank F (H t) ≤ k - 2 := by
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
    let evalPair : C₂.1.submodule →ₗ[F] F × F :=
      { toFun := fun x ↦ ((x : Fin n → F) i, (x : Fin n → F) j)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hker : H {i, j} = LinearMap.ker evalPair := by
      ext x
      simp [H, evalPair, Prod.ext_iff]
    have hrange : LinearMap.range evalPair = ⊤ := by
      by_contra hne_top
      have hlt : LinearMap.range evalPair < ⊤ := lt_of_le_of_ne le_top hne_top
      have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
      rw [finrank_top, Module.finrank_prod, Module.finrank_self] at hfin_lt
      have hC₂P := LinearCode.isProjective_iff.mp (mem_projCodes_iff.mp C₂.2)
      obtain ⟨c₀, hc₀, hc₀j⟩ := (LinearCode.isFullLength_iff.mp hC₂P.1) j
      let p₀ : F × F := evalPair ⟨c₀, hc₀⟩
      have hp₀0 : p₀ ≠ 0 := fun h0 ↦ hc₀j (congr_arg Prod.snd h0)
      have hp₀_mem : p₀ ∈ LinearMap.range evalPair := ⟨⟨c₀, hc₀⟩, rfl⟩
      have hspan_eq : Submodule.span F {p₀} = LinearMap.range evalPair :=
        Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
          hp₀_mem)) (by rw [finrank_span_singleton hp₀0]; omega)
      refine hC₂P.2 i j hij ⟨c₀ i * (c₀ j)⁻¹, fun c hc ↦ ?_⟩
      have hmem : evalPair ⟨c, hc⟩ ∈ Submodule.span F {p₀} := hspan_eq.symm ▸ ⟨⟨c, hc⟩, rfl⟩
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hmem
      have hbi : c i = b * c₀ i := (congr_arg Prod.fst hb).symm
      have hbj : c j = b * c₀ j := (congr_arg Prod.snd hb).symm
      rw [hbi, hbj]
      calc b * c₀ i = b * (c₀ i * ((c₀ j)⁻¹ * c₀ j)) := by
            rw [inv_mul_cancel₀ hc₀j, mul_one]
        _ = c₀ i * (c₀ j)⁻¹ * (b * c₀ j) := by ring
    have hrk := LinearMap.finrank_range_add_finrank_ker evalPair
    rw [hrange, finrank_top, Module.finrank_prod, Module.finrank_self, C₂.1.finrank_submodule,
      ← hker] at hrk
    omega
  let subFinset (W : Submodule F C₂.1.submodule) : Finset C₂.1.submodule :=
    (Finset.univ : Finset W).map ⟨Subtype.val, Subtype.val_injective⟩
  have hcard_sub (W : Submodule F C₂.1.submodule) (hd : Module.finrank F W ≤ k - 2) :
      (subFinset W).card ≤ q ^ (k - 2) := by
    rw [Finset.card_map, Finset.card_univ, Module.card_eq_pow_finrank (K := F)]
    exact Nat.pow_le_pow_right (by omega) hd
  let bad : Finset C₂.1.submodule := subFinset A₀ ∪ pairs.biUnion fun t ↦ subFinset (H t)
  have hbad_lt : bad.card < (Finset.univ : Finset C₂.1.submodule).card := by
    have h1 : bad.card ≤ (subFinset A₀).card + ∑ t ∈ pairs, (subFinset (H t)).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    have h2 : ∑ t ∈ pairs, (subFinset (H t)).card ≤ pairs.card * q ^ (k - 2) :=
      (Finset.sum_le_sum fun t ht ↦ hcard_sub (H t) (hdimH t ht)).trans_eq
        (by simp [Finset.sum_const, smul_eq_mul])
    have h3 : (1 + q) * q ^ (k - 2) < q ^ k := by
      have h1q : 1 + q < q ^ 2 := by
        have hmul : 2 * q ≤ q * q := Nat.mul_le_mul_right q hq2
        rw [sq]; omega
      calc (1 + q) * q ^ (k - 2) < q ^ 2 * q ^ (k - 2) :=
            Nat.mul_lt_mul_of_pos_right h1q (pow_pos (by omega) _)
        _ = q ^ k := by rw [← pow_add, show 2 + (k - 2) = k by omega]
    have huniv : (Finset.univ : Finset C₂.1.submodule).card = q ^ k := by
      rw [Finset.card_univ, Module.card_eq_pow_finrank (K := F), C₂.1.finrank_submodule]
    have hA₀_le := hcard_sub A₀ hdimA₀
    have hp_le : pairs.card * q ^ (k - 2) ≤ q * q ^ (k - 2) := by
      rw [hpairs_card]; exact Nat.mul_le_mul_right _ hq
    have hlin : q ^ (k - 2) + q * q ^ (k - 2) = (1 + q) * q ^ (k - 2) := by ring
    omega
  obtain ⟨v_sub, -, hv_not_bad⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
  refine ⟨v_sub.1, v_sub.2, fun hvC₁ ↦ hv_not_bad ?_, fun i j hij hvij ↦ hv_not_bad ?_⟩
  · exact Finset.mem_union_left _ (Finset.mem_map.mpr
      ⟨⟨v_sub, ⟨hvC₁, v_sub.2⟩⟩, Finset.mem_univ _, rfl⟩)
  · have ht : ({i, j} : Finset (Fin n)) ∈ pairs :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij⟩
    have hvH : v_sub ∈ H {i, j} := by
      rintro m hm
      rcases Finset.mem_insert.mp hm with rfl | hmj
      · exact hvij.1
      · rw [Finset.mem_singleton.mp hmj]; exact hvij.2
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨{i, j}, ht, Finset.mem_map.mpr ⟨⟨v_sub, hvH⟩, Finset.mem_univ _, rfl⟩⟩)

/-- Over a finite field $F$ with $2 \le k \le n$ and $\binom{n}{2} \le |F|$, the projective code
graph $\Pi[n, k]_F$ is preconnected. -/
theorem preconnected_projCodeGraph {n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hq : n.choose 2 ≤ Fintype.card F) :
    (projCodeGraph F n k).Preconnected := by
  classical
  let q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  intro C₁ C₂
  suffices ∀ d : ℕ, ∀ A : projCodes F n k,
      k - Module.finrank F ↥(A.1.submodule ⊓ C₂.1.submodule) = d →
      (projCodeGraph F n k).Reachable A C₂ from this _ C₁ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro A hd
    have hle_k : Module.finrank F ↥(A.1.submodule ⊓ C₂.1.submodule) ≤ k :=
      (Submodule.finrank_mono inf_le_left).trans_eq A.1.finrank_submodule
    rcases eq_or_ne d 0 with rfl | hd0
    · have hinf_eq : A.1.submodule ⊓ C₂.1.submodule = A.1.submodule :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [A.1.finrank_submodule]; omega)
      have hAC₂ : A = C₂ := Subtype.ext (Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq
        (inf_eq_left.mp hinf_eq) (A.1.finrank_submodule.trans C₂.1.finrank_submodule.symm)))
      exact hAC₂ ▸ SimpleGraph.Reachable.rfl
    · rcases eq_or_ne d 1 with rfl | hd1
      · have hadj : (projCodeGraph F n k).Adj A C₂ := by
          rw [projCodeGraph_adj, grassmannGraph_adj]; omega
        exact hadj.reachable
      · have hr_le : Module.finrank F ↥(A.1.submodule ⊓ C₂.1.submodule) ≤ k - 2 := by omega
        obtain ⟨v, hvC₂, hv_not_A, hv_pair⟩ :=
          exists_codeword_notMem_and_pair_nonzero hk hq A C₂ hr_le
        let U' : Grassmannian F (k + 1) (Fin n → F) :=
          ⟨A.1.submodule ⊔ F ∙ v, inferInstance, by
            rw [finrank_sup_span_singleton hv_not_A, A.1.finrank_submodule]⟩
        have hU'_proj : IsProjective U'.submodule :=
          (mem_projCodes_iff.mp A.2).mono le_sup_left
        let B := (Module.finBasis F U'.submodule).reindex
          (finCongr U'.finrank_submodule.symm).symm
        let M' : Matrix (Fin (k + 1)) (Fin n) F := Matrix.of fun i j ↦ (B i : Fin n → F) j
        have hM' : IsGeneratorMatrix U'.submodule M' := isGeneratorMatrix_of_basis B
        have hliM' : LinearIndependent F M'.row := linearIndependent_row_of_basis B
        have hinjM' := vecMulLinear_inj hliM'
        let E : Submodule F (Fin n → F) := (A.1.submodule ⊓ C₂.1.submodule) ⊔ (F ∙ v)
        have hEU' : E ≤ U'.submodule :=
          sup_le (inf_le_left.trans le_sup_left) le_sup_right
        have hv_not_inf : v ∉ A.1.submodule ⊓ C₂.1.submodule := fun h ↦ hv_not_A h.1
        have hdimE : Module.finrank F E =
            Module.finrank F ↥(A.1.submodule ⊓ C₂.1.submodule) + 1 :=
          finrank_sup_span_singleton hv_not_inf
        let A_E : Submodule F (Fin (k + 1) → F) := Submodule.comap M'.vecMulLinear E
        have hmap_AE : Submodule.map M'.vecMulLinear A_E = E := by
          refine Submodule.map_comap_eq_self ?_
          rwa [← Matrix.generatedBy_def, (isGeneratorMatrix_def U'.submodule M').mp hM']
        have hdim_AE : Module.finrank F A_E =
            Module.finrank F ↥(A.1.submodule ⊓ C₂.1.submodule) + 1 := by
          rw [(A_E.equivMapOfInjective M'.vecMulLinear hinjM').finrank_eq, hmap_AE, hdimE]
        let Z : Submodule F (Fin (k + 1) → F) := A_E.euclideanDual
        have hdimZ : Module.finrank F Z = d := by
          have hsum := Submodule.finrank_add_finrank_euclideanDual A_E
          rw [hdim_AE, Fintype.card_fin] at hsum
          change Module.finrank F A_E.euclideanDual = d
          omega
        let pairs : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard 2
        have hpairs_card : pairs.card = n.choose 2 := by simp [pairs]
        let T (t : Finset (Fin n)) : Submodule F Z :=
          (Submodule.span F (M'.col '' (t : Set (Fin n)))).comap Z.subtype
        have hdimT (t : Finset (Fin n)) (ht : t ∈ pairs) : Module.finrank F (T t) ≤ d - 1 := by
          obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp ht).2
          have hlt : T {i, j} < ⊤ := by
            refine lt_of_le_of_ne le_top fun htop ↦ ?_
            have hZ_le : Z ≤ Submodule.span F {M'.col i, M'.col j} := by
              intro z hz
              have hmem : (⟨z, hz⟩ : Z) ∈ T {i, j} := by rw [htop]; trivial
              simpa [T, Set.image_pair] using hmem
            have hspan_le2 :
                Module.finrank F (Submodule.span F {M'.col i, M'.col j}) ≤ 2 := by
              rw [Submodule.span_insert]
              have hmod := Submodule.finrank_sup_add_finrank_inf_eq
                (Submodule.span F {M'.col i}) (Submodule.span F {M'.col j})
              have h1 : Module.finrank F (Submodule.span F {M'.col i}) ≤ 1 :=
                finrank_span_le_card {M'.col i}
              have h2 : Module.finrank F (Submodule.span F {M'.col j}) ≤ 1 :=
                finrank_span_le_card {M'.col j}
              omega
            have hZ_eq : Z = Submodule.span F {M'.col i, M'.col j} :=
              Submodule.eq_of_le_of_finrank_le hZ_le (by rw [hdimZ]; omega)
            have hcol_i : M'.col i ∈ Z := hZ_eq.symm ▸ Submodule.subset_span (by simp)
            have hcol_j : M'.col j ∈ Z := hZ_eq.symm ▸ Submodule.subset_span (by simp)
            have hvE : v ∈ E := Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
            obtain ⟨av, hav_AE, hav_eq⟩ := Submodule.mem_map.mp (hmap_AE.symm ▸ hvE)
            have hvi : v i = 0 := by
              rw [← hav_eq, Matrix.vecMulLinear_apply, Matrix.vecMul_apply]
              exact Submodule.mem_euclideanDual.mp hcol_i av hav_AE
            have hvj : v j = 0 := by
              rw [← hav_eq, Matrix.vecMulLinear_apply, Matrix.vecMul_apply]
              exact Submodule.mem_euclideanDual.mp hcol_j av hav_AE
            exact hv_pair i j hij ⟨hvi, hvj⟩
          have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt
          rw [finrank_top, hdimZ] at hfin_lt
          omega
        let nzFinset (W : Submodule F Z) : Finset Z :=
          ((Finset.univ : Finset W).map ⟨Subtype.val, Subtype.val_injective⟩).erase 0
        have hcard_nz (W : Submodule F Z) (hdW : Module.finrank F W ≤ d - 1) :
            (nzFinset W).card ≤ q ^ (d - 1) - 1 := by
          have h0_mem : (0 : Z) ∈
              (Finset.univ : Finset W).map ⟨Subtype.val, Subtype.val_injective⟩ :=
            Finset.mem_map.mpr ⟨0, Finset.mem_univ _, rfl⟩
          rw [Finset.card_erase_of_mem h0_mem, Finset.card_map, Finset.card_univ,
            Module.card_eq_pow_finrank (K := F)]
          exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hdW) 1
        let bad₂ : Finset Z := insert 0 (pairs.biUnion fun t ↦ nzFinset (T t))
        have hbad₂_lt : bad₂.card < (Finset.univ : Finset Z).card := by
          have h1 : bad₂.card ≤ (∑ t ∈ pairs, (nzFinset (T t)).card) + 1 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le 1)
          have h2 : ∑ t ∈ pairs, (nzFinset (T t)).card ≤ pairs.card * (q ^ (d - 1) - 1) :=
            (Finset.sum_le_sum fun t ht ↦ hcard_nz (T t) (hdimT t ht)).trans_eq
              (by simp [Finset.sum_const, smul_eq_mul])
          have hp_le : pairs.card * (q ^ (d - 1) - 1) ≤ q * (q ^ (d - 1) - 1) := by
            rw [hpairs_card]; exact Nat.mul_le_mul_right _ hq
          have hqd1 : 1 ≤ q ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
          have hmul_sub : q * (q ^ (d - 1) - 1) = q ^ d - q := by
            rw [Nat.mul_sub_one, ← pow_succ', show d - 1 + 1 = d by omega]
          have hqd_ge : q < q ^ d := by
            calc q = q ^ 1 := (pow_one q).symm
              _ < q ^ d := Nat.pow_lt_pow_right (by omega) (by omega)
          have huniv : (Finset.univ : Finset Z).card = q ^ d := by
            rw [Finset.card_univ, Module.card_eq_pow_finrank (K := F), hdimZ]
          omega
        obtain ⟨z, -, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad₂_lt
        let y : Fin (k + 1) → F := z.1
        have hz0 : z ≠ 0 := fun h ↦ hz_not (h ▸ Finset.mem_insert_self 0 _)
        have hy0 : y ≠ 0 := Subtype.coe_injective.ne hz0
        have hy_pair (i j : Fin n) : y ∉ Submodule.span F {M'.col i, M'.col j} := by
          have hex_ne (m : Fin n) : ∃ m' : Fin n, m ≠ m' := by
            by_cases hm0 : m = ⟨0, by omega⟩
            · refine ⟨⟨1, by omega⟩, fun h1 ↦ ?_⟩
              have h01 : (0 : ℕ) = 1 := congr_arg Fin.val (hm0.symm.trans h1)
              omega
            · exact ⟨⟨0, by omega⟩, hm0⟩
          obtain ⟨j', hij'⟩ : ∃ j' : Fin n, i ≠ j' ∧
              Submodule.span F {M'.col i, M'.col j} ≤ Submodule.span F {M'.col i, M'.col j'} := by
            by_cases hij : i = j
            · subst hij
              obtain ⟨j', hj'⟩ := hex_ne i
              exact ⟨j', hj', Submodule.span_mono (by intro x hx; simp at hx; simp [hx])⟩
            · exact ⟨j, hij, le_rfl⟩
          intro hmem
          have hmem' := hij'.2 hmem
          have ht : ({i, j'} : Finset (Fin n)) ∈ pairs :=
            Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hij'.1⟩
          have hzT : z ∈ T {i, j'} := by simpa [T, Set.image_pair] using hmem'
          exact hz_not (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨{i, j'}, ht,
            Finset.mem_erase.mpr ⟨hz0, Finset.mem_map.mpr ⟨⟨z, hzT⟩, Finset.mem_univ _, rfl⟩⟩⟩))
        have hy_proj : y ∈ projDualSet M' :=
          mem_projDualSet_iff_forall_notMem_span_pair.mpr ⟨hy0, hy_pair⟩
        let C' : projCodes F n k :=
          ⟨⟨codeHyperplane M' y, inferInstance, finrank_codeHyperplane hliM' hy0⟩,
            mem_projCodes_iff.mpr
              ((isProjective_codeHyperplane_iff hM' hU'_proj hy0).mpr hy_proj)⟩
        have hE_le_C' : E ≤ C'.1.submodule := by
          intro x hx
          obtain ⟨a, ha_AE, rfl⟩ := Submodule.mem_map.mp (hmap_AE.symm ▸ hx)
          exact mem_codeHyperplane_iff.mpr
            ⟨a, Submodule.mem_euclideanDual.mp z.2 a ha_AE, rfl⟩
        have hv_C' : v ∈ C'.1.submodule :=
          hE_le_C' (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v))
        have hC'_le_U' : C'.1.submodule ≤ U'.submodule :=
          (codeHyperplane_le_generatedBy M' y).trans_eq ((isGeneratorMatrix_def _ _).mp hM')
        have hlt_sup : A.1.submodule < A.1.submodule ⊔ C'.1.submodule :=
          lt_of_le_of_ne le_sup_left fun heq ↦
            hv_not_A (heq.symm ▸ Submodule.mem_sup_right hv_C')
        have hsup_le_U' : A.1.submodule ⊔ C'.1.submodule ≤ U'.submodule :=
          sup_le le_sup_left hC'_le_U'
        have hadj : (projCodeGraph F n k).Adj A C' := by
          rw [projCodeGraph_adj, grassmannGraph_adj_iff_finrank_sup_eq]
          have hfin_lt := Submodule.finrank_lt_finrank_of_lt hlt_sup
          have hfin_le := Submodule.finrank_mono hsup_le_U'
          rw [A.1.finrank_submodule] at hfin_lt
          rw [U'.finrank_submodule] at hfin_le
          omega
        have hinc : A.1.submodule ⊓ C₂.1.submodule < C'.1.submodule ⊓ C₂.1.submodule := by
          refine lt_of_le_of_ne
            (le_inf (le_sup_left.trans hE_le_C') inf_le_right) fun heq ↦ hv_not_A ?_
          have hv_inf : v ∈ C'.1.submodule ⊓ C₂.1.submodule := ⟨hv_C', hvC₂⟩
          rw [← heq] at hv_inf
          exact hv_inf.1
        have hfin_inc := Submodule.finrank_lt_finrank_of_lt hinc
        exact hadj.reachable.trans (ih _ (by omega) C' rfl)

/-- Over a finite field $F$ of cardinality $q \ge \binom{n}{2}$ with $2 \le k \le n$, the
projective code graph $\Pi[n, k]_q$ is connected. -/
theorem connected_projCodeGraph {n k : ℕ}
    (hk : 2 ≤ k) (hkn : k ≤ n) (hq : n.choose 2 ≤ Fintype.card F) :
    (projCodeGraph F n k).Connected := by
  obtain ⟨P, hP⟩ := nonempty_projCodes_of_choose_two_le (F := F) hk hkn hq
  exact { preconnected := preconnected_projCodeGraph hk hkn hq, nonempty := ⟨⟨P, hP⟩⟩ }

end Connectedness

end Papers.arxiv_2509_17958
