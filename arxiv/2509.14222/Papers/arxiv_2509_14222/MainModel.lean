module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juvenal Murwanashyaka,
   "Friedman's $\mathsf{WD}$ is not parameter-free sequential", arXiv:2509.14222,
   https://arxiv.org/abs/2509.14222. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14222.GoodExtensions

/-!
# Generic Model `\mathcal{V}^\star`, Homogeneity, and Non-Parameter-Free Sequentiality

This module formalizes Section 3 and Section 1 of Murwanashyaka (`arXiv:2509.14222`):

1. `genericAutomorphism` and `sec3Theorem` (unlabelled theorem in Section 3): for any
   $\mathcal{D}$-generic filter $G \subseteq \mathbb{P}$, the structure
   $\mathcal{V}^\star = (V^\star, \in^\star)$ induced by $(\cdot)^\star = \bigcup G$ models
   $\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$ and admits an automorphism
   $F^k_\ell : \mathcal{V}^\star \to \mathcal{V}^\star$ sending $\mathsf{c}_k \mapsto
   \mathsf{c}_\ell$ for all $k, \ell \in \mathbb{Z}$.
2. `maintheorem` (`Theorem maintheorem`): existence of a countable homogeneous model of
   $\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$.
3. `not_isParameterFreeSequential_wdExtBuBi` (Corollary in Section 1), together with
   `not_isParameterFreeSequential_wdExt` and `not_isParameterFreeSequential_wd`: none of
   $\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$, $\mathsf{WD} + \mathsf{EXT}$, or
   $\mathsf{WD}$ is parameter-free sequential.

## Main declarations

- `Papers.arxiv_2509_14222.genericAutomorphism`: back-and-forth automorphism
  $F^k_\ell : \mathcal{V}^\star \simeq[L_\in] \mathcal{V}^\star$ mapping $\mathsf{c}_k \mapsto
  \mathsf{c}_\ell$.
- `Papers.arxiv_2509_14222.genericAutomorphism_apply_c`: evaluation
  `genericAutomorphism hG k l (c k) = c l`.
- `Papers.arxiv_2509_14222.sec3Theorem`, `Papers.arxiv_2509_14222.sec3Theorem_self_mem`:
  Section 3 main theorem on generic models and self-membership $\forall x [x \in x]$.
- `Papers.arxiv_2509_14222.maintheorem`: `Theorem maintheorem` (existence of a homogeneous model
  of `wdExtBuBiTheory`).
- `Papers.arxiv_2509_14222.not_isParameterFreeSequential_wdExtBuBi`: Corollary showing
  `wdExtBuBiTheory` is not parameter-free sequential.
- `Papers.arxiv_2509_14222.not_isParameterFreeSequential_wdExt`,
  `Papers.arxiv_2509_14222.not_isParameterFreeSequential_wd`: non-parameter-free sequentiality
  of `wdExtTheory` and `wdTheory`.
-/

@[expose] public section

namespace Papers.arxiv_2509_14222

open FirstOrder FirstOrder.Language

section BackAndForth

/-- Fixed enumeration of the countable set `VStar`. -/
def enumVStar : ℕ ≃ VStar :=
  Equiv.intEquivNat.symm.trans vStarEquivInt.symm

/-- Finite partial isomorphism stage in the back-and-forth construction between `c k` and `c l`. -/
structure BackForthStage (G : Order.PFilter ForcingCond) (k l : ℤ) where
  /-- List of matched pairs `(a_i, b_i)`. -/
  pairs : List (VStar × VStar)
  /-- Domain coordinates are pairwise distinct. -/
  nodup_fst : (pairs.map Prod.fst).Nodup
  /-- Codomain coordinates are pairwise distinct. -/
  nodup_snd : (pairs.map Prod.snd).Nodup
  /-- The prescribed base pair `(c k, c l)` belongs to `pairs`. -/
  mem_base : (c k, c l) ∈ pairs
  /-- Some condition in the generic filter `G` certifies `Good2 σ pairs`. -/
  good2_witness : ∃ σ ∈ G, Good2 σ pairs

/-- Base stage `[(c k, c l)]` for any `dFamily`-generic filter `G`. -/
theorem exists_baseBackForthStage {G : Order.PFilter ForcingCond}
    (hG : G.IsGeneric dFamily) (k l : ℤ) :
    ∃ stage : BackForthStage G k l, stage.pairs = [(c k, c l)] := by
  have hk_mem : gSet [] (c k) ∈ dFamily := Or.inr ⟨([], c k), rfl⟩
  have hl_mem : gSet [] (c l) ∈ dFamily := Or.inr ⟨([], c l), rfl⟩
  obtain ⟨τ₀, hτ₀_set, hτ₀G⟩ := hG (gSet [] (c k)) hk_mem
  obtain ⟨τ₁, hτ₁_set, hτ₁G⟩ := hG (gSet [] (c l)) hl_mem
  have hx_ex : ∃ x : VStar, Good2 τ₀ [(c k, x)] := by
    rcases hτ₀_set with h | hnot
    · simpa using h
    · exact absurd ⟨τ₀, le_rfl, good2_nil τ₀⟩ hnot
  have hy_ex : ∃ y : VStar, Good2 τ₁ [(c l, y)] := by
    rcases hτ₁_set with h | hnot
    · simpa using h
    · exact absurd ⟨τ₁, le_rfl, good2_nil τ₁⟩ hnot
  obtain ⟨x, hx⟩ := hx_ex
  obtain ⟨y, hy⟩ := hy_ex
  obtain ⟨σ₀, hσ₀G, hle₀, hle₁⟩ := G.directed τ₀ hτ₀G τ₁ hτ₁G
  have hgood_k : Good1 σ₀ [c k] := by
    simpa using firstLemmaGood_good1 hle₀ hx.1
  have hgood_l : Good1 σ₀ [c l] := by
    simpa using firstLemmaGood_good1 hle₁ hy.1
  refine ⟨{
    pairs := [(c k, c l)]
    nodup_fst := List.nodup_singleton _
    nodup_snd := List.nodup_singleton _
    mem_base := List.mem_singleton.mpr rfl
    good2_witness := ⟨σ₀, hσ₀G, secondLemmaGood σ₀ hgood_k hgood_l⟩ }, rfl⟩

/-- One-sided extension of a `Good2`-certified stage by a domain element `a`. -/
theorem extend_good2_in_filter {G : Order.PFilter ForcingCond}
    (hG : G.IsGeneric dFamily) {s : List (VStar × VStar)}
    (hs_fst : (s.map Prod.fst).Nodup) (hs_snd : (s.map Prod.snd).Nodup)
    (hgood : ∃ σ ∈ G, Good2 σ s) (a : VStar) :
    ∃ (s' : List (VStar × VStar)),
      s ⊆ s' ∧ a ∈ s'.map Prod.fst ∧
      (s'.map Prod.fst).Nodup ∧ (s'.map Prod.snd).Nodup ∧
      ∃ σ' ∈ G, Good2 σ' s' := by
  by_cases ha : a ∈ s.map Prod.fst
  · exact ⟨s, List.Subset.refl _, ha, hs_fst, hs_snd, hgood⟩
  · obtain ⟨σn, hσnG, hgoodn⟩ := hgood
    obtain ⟨τ, hτ_set, hτG⟩ := hG (gSet s a) (Or.inr ⟨(s, a), rfl⟩)
    obtain ⟨σ', hσ'G, hle_n, hle_τ⟩ := G.directed σn hσnG τ hτG
    have hgood'_s : Good2 σ' s := firstLemmaGood_good2 hle_n hgoodn
    have hb_ex : ∃ b : VStar, Good2 τ (s ++ [(a, b)]) := by
      rcases hτ_set with h | hnot
      · exact h
      · exact absurd ⟨σ', hle_τ, hgood'_s⟩ hnot
    obtain ⟨b, hb⟩ := hb_ex
    have hgood'_ext : Good2 σ' (s ++ [(a, b)]) := firstLemmaGood_good2 hle_τ hb
    have hnb : b ∉ s.map Prod.snd := by
      intro hb_mem
      obtain ⟨p, hp, hpb⟩ := List.mem_map.mp hb_mem
      rcases hgood'_ext with ⟨_, _, f, hf⟩
      have ha_Δ : a ∈ DeltaList σ' ((s ++ [(a, b)]).map Prod.fst) :=
        mem_deltaList_of_mem (by simp)
      have hp_Δ : p.1 ∈ DeltaList σ' ((s ++ [(a, b)]).map Prod.fst) :=
        mem_deltaList_of_mem (by simp [List.mem_map.mpr ⟨p, hp, rfl⟩])
      have hfa : (f ⟨a, ha_Δ⟩).1 = b := hf (a, b) (by simp) ha_Δ
      have hfp : (f ⟨p.1, hp_Δ⟩).1 = p.2 := hf p (List.mem_append_left _ hp) hp_Δ
      have hsub : (⟨a, ha_Δ⟩ : {x // x ∈ DeltaList σ' ((s ++ [(a, b)]).map Prod.fst)}) =
          ⟨p.1, hp_Δ⟩ := f.injective (Subtype.ext (hfa.trans (hpb.symm.trans hfp.symm)))
      have hap : a = p.1 := congrArg Subtype.val hsub
      exact ha (hap ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
    refine ⟨s ++ [(a, b)], List.subset_append_left _ _, by simp, ?_, ?_, ⟨σ', hσ'G, hgood'_ext⟩⟩
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hs_fst, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy hxy
      exact ha hx
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hs_snd, List.nodup_singleton _, fun x hx y hy hxy ↦ ?_⟩
      simp only [List.mem_singleton] at hy
      subst hy hxy
      exact hnb hx

/-- Alternating forward/backward extension step in the back-and-forth construction. -/
theorem exists_nextBackForthStage {G : Order.PFilter ForcingCond}
    (hG : G.IsGeneric dFamily) (k l : ℤ) (n : ℕ) (stage : BackForthStage G k l) :
    ∃ next : BackForthStage G k l,
      stage.pairs ⊆ next.pairs ∧
      (n % 2 = 0 → enumVStar (n / 2) ∈ next.pairs.map Prod.fst) ∧
      (n % 2 ≠ 0 → enumVStar (n / 2) ∈ next.pairs.map Prod.snd) := by
  by_cases heven : n % 2 = 0
  · obtain ⟨s', hsub, ha, hfst, hsnd, hgood⟩ := extend_good2_in_filter hG
      stage.nodup_fst stage.nodup_snd stage.good2_witness (enumVStar (n / 2))
    refine ⟨{
      pairs := s'
      nodup_fst := hfst
      nodup_snd := hsnd
      mem_base := hsub stage.mem_base
      good2_witness := hgood }, hsub, fun _ ↦ ha, fun h ↦ absurd heven h⟩
  · have hswap_fst : ((stage.pairs.map Prod.swap).map Prod.fst).Nodup := by
      have : (stage.pairs.map Prod.swap).map Prod.fst = stage.pairs.map Prod.snd := by
        simp [Function.comp_def]
      rw [this]; exact stage.nodup_snd
    have hswap_snd : ((stage.pairs.map Prod.swap).map Prod.snd).Nodup := by
      have : (stage.pairs.map Prod.swap).map Prod.snd = stage.pairs.map Prod.fst := by
        simp [Function.comp_def]
      rw [this]; exact stage.nodup_fst
    have hswap_good : ∃ σ ∈ G, Good2 σ (stage.pairs.map Prod.swap) := by
      obtain ⟨σ, hσG, hgood⟩ := stage.good2_witness
      exact ⟨σ, hσG, hgood.symm⟩
    obtain ⟨s_sw', hsub_sw, hb_sw, hfst_sw, hsnd_sw, ⟨σ', hσ'G, hgood_sw⟩⟩ :=
      extend_good2_in_filter hG hswap_fst hswap_snd hswap_good (enumVStar (n / 2))
    let s' := s_sw'.map Prod.swap
    have hsub : stage.pairs ⊆ s' := by
      intro p hp
      have hp_sw : p.swap ∈ s_sw' := hsub_sw (List.mem_map.mpr ⟨p, hp, rfl⟩)
      exact List.mem_map.mpr ⟨p.swap, hp_sw, Prod.swap_swap p⟩
    have hfst : (s'.map Prod.fst).Nodup := by
      have : s'.map Prod.fst = s_sw'.map Prod.snd := by simp [s', Function.comp_def]
      rw [this]; exact hsnd_sw
    have hsnd : (s'.map Prod.snd).Nodup := by
      have : s'.map Prod.snd = s_sw'.map Prod.fst := by simp [s', Function.comp_def]
      rw [this]; exact hfst_sw
    have hb : enumVStar (n / 2) ∈ s'.map Prod.snd := by
      have : s'.map Prod.snd = s_sw'.map Prod.fst := by simp [s', Function.comp_def]
      rw [this]; exact hb_sw
    refine ⟨{
      pairs := s'
      nodup_fst := hfst
      nodup_snd := hsnd
      mem_base := hsub stage.mem_base
      good2_witness := ⟨σ', hσ'G, hgood_sw.symm⟩ }, hsub, fun h ↦ absurd h heven, fun _ ↦ hb⟩

/-- Sequence of finite partial isomorphism stages in the back-and-forth construction. -/
noncomputable def backForthSeq {G : Order.PFilter ForcingCond}
    (hG : G.IsGeneric dFamily) (k l : ℤ) : (n : ℕ) → BackForthStage G k l
  | 0 => Classical.choose (exists_baseBackForthStage hG k l)
  | n + 1 => Classical.choose (exists_nextBackForthStage hG k l n (backForthSeq hG k l n))

/-- Uniqueness of second coordinate when first coordinates are `Nodup`. -/
lemma eq_snd_of_nodup_fst : ∀ {ps : List (VStar × VStar)},
    (ps.map Prod.fst).Nodup → ∀ {x y₁ y₂ : VStar}, (x, y₁) ∈ ps → (x, y₂) ∈ ps → y₁ = y₂
  | [], _, _, _, _, h₁, _ => by simp at h₁
  | p :: ps, hn, x, y₁, y₂, h₁, h₂ => by
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with h2eq | h₂'
    · exact (Prod.mk.inj h2eq).2.symm
    · exact absurd (List.mem_map.mpr ⟨(x, y₂), h₂', rfl⟩) hn.1
    · subst h2eq
      have hnx : x ∉ List.map Prod.fst ps := hn.1
      exact False.elim (hnx (List.mem_map.mpr ⟨(x, y₁), h₁', rfl⟩))
    · exact eq_snd_of_nodup_fst hn.2 h₁' h₂'

/-- Uniqueness of first coordinate when second coordinates are `Nodup`. -/
lemma eq_fst_of_nodup_snd {ps : List (VStar × VStar)}
    (hn : (ps.map Prod.snd).Nodup) {x₁ x₂ y : VStar} (h₁ : (x₁, y) ∈ ps) (h₂ : (x₂, y) ∈ ps) :
    x₁ = x₂ := by
  have hn' : ((ps.map Prod.swap).map Prod.fst).Nodup := by
    have : (ps.map Prod.swap).map Prod.fst = ps.map Prod.snd := by simp [Function.comp_def]
    rw [this]; exact hn
  exact eq_snd_of_nodup_fst hn' (List.mem_map.mpr ⟨(x₁, y), h₁, rfl⟩)
    (List.mem_map.mpr ⟨(x₂, y), h₂, rfl⟩)

/-- Monotonicity of the back-and-forth stage sequence. -/
lemma backForthSeq_mono {G : Order.PFilter ForcingCond}
    (hG : G.IsGeneric dFamily) (k l : ℤ) {m n : ℕ} (hmn : m ≤ n) :
    (backForthSeq hG k l m).pairs ⊆ (backForthSeq hG k l n).pairs := by
  induction hmn with
  | refl => exact List.Subset.refl _
  | step _ ih =>
    exact List.Subset.trans ih (Classical.choose_spec
      (exists_nextBackForthStage hG k l _ (backForthSeq hG k l _))).1

/-- Underlying bijection `VStar ≃ VStar` constructed by back-and-forth from `backForthSeq`. -/
noncomputable def backForthEquiv {G : Order.PFilter ForcingCond}
    (hG : G.IsGeneric dFamily) (k l : ℤ) : VStar ≃ VStar := by
  classical
  let seq := backForthSeq hG k l
  have htot_fwd : ∀ x : VStar, ∃ y : VStar, ∃ n : ℕ, (x, y) ∈ (seq n).pairs := by
    intro x
    let i := enumVStar.symm x
    have hmem : enumVStar ((2 * i) / 2) ∈ (seq (2 * i + 1)).pairs.map Prod.fst :=
      (Classical.choose_spec (exists_nextBackForthStage hG k l (2 * i) (seq (2 * i)))).2.1
        (Nat.mul_mod_right 2 i)
    have hx : x ∈ (seq (2 * i + 1)).pairs.map Prod.fst := by
      simpa [i, Nat.mul_div_right _ (by decide : 0 < 2)] using hmem
    obtain ⟨p, hp, hpx⟩ := List.mem_map.mp hx
    exact ⟨p.2, 2 * i + 1, hpx ▸ hp⟩
  have htot_bwd : ∀ y : VStar, ∃ x : VStar, ∃ n : ℕ, (x, y) ∈ (seq n).pairs := by
    intro y
    let i := enumVStar.symm y
    have hodd : (2 * i + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * i + 1) / 2 = i := by omega
    have hmem : enumVStar ((2 * i + 1) / 2) ∈ (seq (2 * i + 2)).pairs.map Prod.snd :=
      (Classical.choose_spec
        (exists_nextBackForthStage hG k l (2 * i + 1) (seq (2 * i + 1)))).2.2 hodd
    have hy : y ∈ (seq (2 * i + 2)).pairs.map Prod.snd := by
      simpa [i, hdiv] using hmem
    obtain ⟨p, hp, hpy⟩ := List.mem_map.mp hy
    exact ⟨p.1, 2 * i + 2, hpy ▸ hp⟩
  let toFun : VStar → VStar := fun x ↦ Classical.choose (htot_fwd x)
  let invFun : VStar → VStar := fun y ↦ Classical.choose (htot_bwd y)
  have hto_mem : ∀ x : VStar, ∃ n : ℕ, (x, toFun x) ∈ (seq n).pairs :=
    fun x ↦ Classical.choose_spec (htot_fwd x)
  have hinv_mem : ∀ y : VStar, ∃ n : ℕ, (invFun y, y) ∈ (seq n).pairs :=
    fun y ↦ Classical.choose_spec (htot_bwd y)
  have huniq_snd : ∀ {m n : ℕ} {x y₁ y₂ : VStar},
      (x, y₁) ∈ (seq m).pairs → (x, y₂) ∈ (seq n).pairs → y₁ = y₂ := by
    intro m n x y₁ y₂ h₁ h₂
    exact eq_snd_of_nodup_fst (seq (max m n)).nodup_fst
      (backForthSeq_mono hG k l (le_max_left m n) h₁)
      (backForthSeq_mono hG k l (le_max_right m n) h₂)
  have huniq_fst : ∀ {m n : ℕ} {x₁ x₂ y : VStar},
      (x₁, y) ∈ (seq m).pairs → (x₂, y) ∈ (seq n).pairs → x₁ = x₂ := by
    intro m n x₁ x₂ y h₁ h₂
    exact eq_fst_of_nodup_snd (seq (max m n)).nodup_snd
      (backForthSeq_mono hG k l (le_max_left m n) h₁)
      (backForthSeq_mono hG k l (le_max_right m n) h₂)
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ by
        obtain ⟨m, hm⟩ := hto_mem x
        obtain ⟨n, hn⟩ := hinv_mem (toFun x)
        exact huniq_fst hn hm
      right_inv := fun y ↦ by
        obtain ⟨m, hm⟩ := hinv_mem y
        obtain ⟨n, hn⟩ := hto_mem (invFun y)
        exact huniq_snd hn hm }

/-- Every element `x : VStar` is matched with `backForthEquiv hG k l x` at some finite stage. -/
lemma backForthEquiv_mem_stage {G : Order.PFilter ForcingCond}
    (hG : G.IsGeneric dFamily) (k l : ℤ) (x : VStar) :
    ∃ n : ℕ, (x, backForthEquiv hG k l x) ∈ (backForthSeq hG k l n).pairs := by
  classical
  dsimp only [backForthEquiv]
  generalize_proofs htot_fwd _
  exact Classical.choose_spec (htot_fwd x)

/-- Back-and-forth automorphism $F^k_\ell : \mathcal{V}^\star \simeq[L_\in] \mathcal{V}^\star$
for any `dFamily`-generic filter `G` and `k, l : ℤ`, mapping `c k ↦ c l`. -/
noncomputable def genericAutomorphism {G : Order.PFilter ForcingCond}
    (hG : G.IsGeneric dFamily) (k l : ℤ) :
    @Language.Equiv Language.setTheory VStar VStar
      (relStructure (memStar (unionStarEquiv G (fun _ hD ↦ Or.inl hD) hG)))
      (relStructure (memStar (unionStarEquiv G (fun _ hD ↦ Or.inl hD) hG))) := by
  let _ : Language.setTheory.Structure VStar :=
    relStructure (memStar (unionStarEquiv G (fun _ hD ↦ Or.inl hD) hG))
  let star := unionStarEquiv G (fun _ hD ↦ Or.inl hD) hG
  let e := backForthEquiv hG k l
  refine Language.Equiv.mk e (fun f _ ↦ f.elim) fun {n} r xs ↦ ?_
  cases r with
  | mem =>
    simp only [relMap_relStructure, Function.comp_apply, memStar_iff]
    let u := xs 0
    let v := xs 1
    obtain ⟨n₁, hn₁⟩ := backForthEquiv_mem_stage hG k l u
    obtain ⟨n₂, hn₂⟩ := backForthEquiv_mem_stage hG k l v
    let m := max n₁ n₂
    have hum : (u, e u) ∈ (backForthSeq hG k l m).pairs :=
      backForthSeq_mono hG k l (le_max_left n₁ n₂) hn₁
    have hvm : (v, e v) ∈ (backForthSeq hG k l m).pairs :=
      backForthSeq_mono hG k l (le_max_right n₁ n₂) hn₂
    obtain ⟨σ, hσG, hxs_good, hys_good, f, hf⟩ := (backForthSeq hG k l m).good2_witness
    have hu_Δ : u ∈ DeltaList σ ((backForthSeq hG k l m).pairs.map Prod.fst) :=
      mem_deltaList_of_mem (List.mem_map.mpr ⟨(u, e u), hum, rfl⟩)
    have hv_Δ : v ∈ DeltaList σ ((backForthSeq hG k l m).pairs.map Prod.fst) :=
      mem_deltaList_of_mem (List.mem_map.mpr ⟨(v, e v), hvm, rfl⟩)
    have heu_Δ : e u ∈ DeltaList σ ((backForthSeq hG k l m).pairs.map Prod.snd) :=
      mem_deltaList_of_mem (List.mem_map.mpr ⟨(u, e u), hum, rfl⟩)
    have hev_Δ : e v ∈ DeltaList σ ((backForthSeq hG k l m).pairs.map Prod.snd) :=
      mem_deltaList_of_mem (List.mem_map.mpr ⟨(v, e v), hvm, rfl⟩)
    obtain ⟨Xv, hXv⟩ := ForcingCond.mem_dom_iff.mp (hxs_good.1 hv_Δ)
    obtain ⟨Xev, hXev⟩ := ForcingCond.mem_dom_iff.mp (hys_good.1 hev_Δ)
    have hstar_v : star v = Xv :=
      (unionStarEquiv_apply_iff G (fun _ hD ↦ Or.inl hD) hG v Xv).mpr ⟨σ, hσG, hXv⟩
    have hstar_ev : star (e v) = Xev :=
      (unionStarEquiv_apply_iff G (fun _ hD ↦ Or.inl hD) hG (e v) Xev).mpr ⟨σ, hσG, hXev⟩
    have hrel := f.map_rel_iff (a := ⟨u, hu_Δ⟩) (b := ⟨v, hv_Δ⟩)
    change sigmaMem σ (f ⟨u, hu_Δ⟩).1 (f ⟨v, hv_Δ⟩).1 ↔ sigmaMem σ u v at hrel
    have hfu : f ⟨u, hu_Δ⟩ = ⟨e u, heu_Δ⟩ := Subtype.ext (hf (u, e u) hum hu_Δ)
    have hfv : f ⟨v, hv_Δ⟩ = ⟨e v, hev_Δ⟩ := Subtype.ext (hf (v, e v) hvm hv_Δ)
    rw [hfu, hfv] at hrel
    change e u ∈ (star (e v) : Set VStar) ↔ u ∈ (star v : Set VStar)
    rw [hstar_v, hstar_ev]
    refine ⟨fun heu_Xev ↦ ?_, fun hu_Xv ↦ ?_⟩
    · obtain ⟨X, hX, huX⟩ := hrel.mp ⟨Xev, hXev, heu_Xev⟩
      exact Option.some.inj (hXv.symm.trans hX) ▸ huX
    · obtain ⟨X, hX, heuX⟩ := hrel.mpr ⟨Xv, hXv, hu_Xv⟩
      exact Option.some.inj (hXev.symm.trans hX) ▸ heuX

/-- The back-and-forth automorphism `genericAutomorphism hG k l` maps `c k` to `c l`. -/
@[simp]
theorem genericAutomorphism_apply_c {G : Order.PFilter ForcingCond}
    (hG : G.IsGeneric dFamily) (k l : ℤ) :
    genericAutomorphism hG k l (c k) = c l := by
  obtain ⟨n, hn⟩ := backForthEquiv_mem_stage hG k l (c k)
  exact eq_snd_of_nodup_fst (backForthSeq hG k l n).nodup_fst hn
    (backForthSeq_mono hG k l (Nat.zero_le n) (backForthSeq hG k l 0).mem_base)

end BackAndForth

section MainResults

/-- Unlabelled main theorem of Section 3: for any `dFamily`-generic filter `G`, the generic
structure `(VStar, relStructure (memStar star))` induced by `star = ⋃ G` satisfies
`Function.Bijective star`, models `wdExtBuBiTheory` ($\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} +
\mathsf{BI}$), and admits an automorphism mapping `c k ↦ c l` for all `k, l : ℤ`. -/
theorem sec3Theorem {G : Order.PFilter ForcingCond} (hG : G.IsGeneric dFamily) :
    let star := unionStarEquiv G (fun _ hD ↦ Or.inl hD) hG
    let _ : Language.setTheory.Structure VStar := relStructure (memStar star)
    Function.Bijective star ∧
    (VStar ⊨ wdExtBuBiTheory) ∧
    (∀ k l : ℤ, ∃ F : VStar ≃[Language.setTheory] VStar, F (c k) = c l) := by
  intro star inst
  exact ⟨secondBasicLemma_bijection G (fun _ hD ↦ Or.inl hD) hG,
    firstBasicLemma (secondBasicLemma_bijection G (fun _ hD ↦ Or.inl hD) hG),
    fun k l ↦ ⟨genericAutomorphism hG k l, genericAutomorphism_apply_c hG k l⟩⟩

/-- Every element of the generic model $\mathcal{V}^\star$ is self-membered
($\mathcal{V}^\star \models \forall x [x \in x]$, `friedman_wd.tex`, lines 298 and 443). -/
theorem sec3Theorem_self_mem {G : Order.PFilter ForcingCond} (hG : G.IsGeneric dFamily)
    (u : VStar) :
    memStar (unionStarEquiv G (fun _ hD ↦ Or.inl hD) hG) u u := by
  let star := unionStarEquiv G (fun _ hD ↦ Or.inl hD) hG
  obtain ⟨σ, _, hσ⟩ := (unionStarEquiv_apply_iff G (fun _ hD ↦ Or.inl hD) hG u (star u)).mp rfl
  exact σ.self_mem hσ

/-- `Theorem maintheorem`: there exists a countable homogeneous model $\mathcal{V}^\star$ of
$\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$. -/
theorem maintheorem :
    ∃ (M : Type) (_ : Nonempty M) (_ : Countable M) (_ : Language.setTheory.Structure M),
      (M ⊨ wdExtBuBiTheory) ∧
      (∀ a b : M, ∃ F : M ≃[Language.setTheory] M, F a = b) := by
  obtain ⟨G, hG⟩ := exists_generic_dFamily
  let star := unionStarEquiv G (fun _ hD ↦ Or.inl hD) hG
  let inst : Language.setTheory.Structure VStar := relStructure (memStar star)
  obtain ⟨_, hmod, hhom⟩ := sec3Theorem hG
  refine ⟨VStar, inferInstance, inferInstance, inst, hmod, fun a b ↦ ?_⟩
  obtain ⟨F, hF⟩ := hhom a.idx b.idx
  refine ⟨F, ?_⟩
  simpa using hF

/-- Corollary in Section 1: $\mathsf{WD} + \mathsf{EXT} + \mathsf{BU} + \mathsf{BI}$ is not
parameter-free sequential. -/
theorem not_isParameterFreeSequential_wdExtBuBi :
    ¬ IsParameterFreeSequential wdExtBuBiTheory := by
  obtain ⟨M, _, _, inst, hmod, hhom⟩ := maintheorem
  exact not_isParameterFreeSequential_of_homogeneous_model M hhom

/-- $\mathsf{WD} + \mathsf{EXT}$ is not parameter-free sequential. -/
theorem not_isParameterFreeSequential_wdExt :
    ¬ IsParameterFreeSequential wdExtTheory := by
  intro h
  refine not_isParameterFreeSequential_wdExtBuBi (h.mono ?_)
  intro φ hφ
  rcases hφ with hwd | hext
  · exact Or.inl hwd
  · exact Or.inr (by simp at hext; simp [hext])

/-- Friedman's $\mathsf{WD}$ is not parameter-free sequential (answering Visser's question). -/
theorem not_isParameterFreeSequential_wd :
    ¬ IsParameterFreeSequential wdTheory := by
  intro h
  refine not_isParameterFreeSequential_wdExt (h.mono ?_)
  exact Set.subset_union_left

end MainResults

end Papers.arxiv_2509_14222
