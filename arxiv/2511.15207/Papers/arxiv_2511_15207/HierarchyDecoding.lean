module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofeng Guan, Gaojun Luo, Lan Luo,
   Yangyang Fei, Hong Wang, "Generalized Repetition Codes and Their Application to HARQ",
   arXiv:2511.15207 (v1), https://arxiv.org/abs/2511.15207. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15207.BlockBounds

/-!
# Distance Hierarchy Reductions, Multi-Round Decoding, and Concrete Witnesses

Boundary reductions of SBDH/SHDH at `r = 1` and `r = m`, multi-round combinatorial unique decoding
and Chase majority-voting error recovery, Table I error-pattern counts, and concrete non-vacuity
witnesses (`arXiv:2511.15207v1`):

* **Hierarchy boundary reductions**: `subHammingMinDist_one`, `subBlockMinDist_one`,
  `subBlockMinDist_self`, `subHammingMinDist_self`, `subBlockMinDist_one_typeIGRC`,
  `subHammingMinDist_one_typeIIGRC`, and `subBlockMinDist_one_typeIIGRC`.
* **Combinatorial multi-round decoding & Chase majority voting**: `blockDist_unique_decoding`,
  `blockWeight_error_detection`, `subBlockCodeFinset_unique_decoding`,
  `subBlockCodeFinset_hamming_unique_decoding`, `chaseMajorityVote`,
  `chaseMajorityVote_eq_of_lt_half`, `chaseMajorityVote_unique_decoding`, and Table I counts
  `correctable_pattern_types_counts`.
* **Intended-domain witnesses**: `exists_nondegenerate_typeIGRC_witness`,
  `exists_nondegenerate_typeIIGRC_witness`, and
  `exists_outperformsExtensionField_typeIIGRC_witness`.

## Source correspondence

* Section II.A (line 260), Section III.A–B (`\label{Def_sub-block distance}`, Table I, Example 1,
  lines 473–745) of `arXiv:2511.15207v1`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2511_15207

private lemma eq_finProdFinEquiv_of_symm_eq {m n : ℕ} {k : Fin (m * n)} {r : Fin m} {i : Fin n}
    (h : finProdFinEquiv.symm k = (r, i)) : k = finProdFinEquiv (r, i) :=
  (finProdFinEquiv.apply_symm_apply k).symm.trans (congrArg finProdFinEquiv h)

/-! ### 1. Sub-block and sub-Hamming distance hierarchy reductions (`r = 1` and `r = m`) -/

section HierarchyReductions

private lemma hammingDist_comp_right {α β F : Type*} [Fintype α] [Fintype β] [DecidableEq F]
    (e : α ≃ β) (x y : β → F) : hammingDist (x ∘ e) (y ∘ e) = hammingDist x y := by
  rw [hammingDist, hammingDist]
  refine Finset.card_bij (t := Finset.univ.filter fun b ↦ x b ≠ y b) (fun a _ ↦ e a)
    (fun a ha ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ _ _ h ↦ e.injective h) (fun b hb ↦ ⟨e.symm b, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hb).2⟩, e.apply_symm_apply b⟩)

private lemma hammingMinDist_subBlockCodeFinset_singleton {F : Type*} [Semiring F] [DecidableEq F]
    {m n : ℕ} (C : TauCeti.LinearCode F (Fin (m * n))) (i : Fin m) :
    (subBlockCodeFinset C {i} : Set (Fin (({i} : Finset (Fin m)).card * n) → F)).hammingMinDist =
      (C.map (blockProj F m n i) : Set (Fin n → F)).hammingMinDist := by
  let e : Fin (({i} : Finset (Fin m)).card * n) ≃ Fin n := finCongr (by simp)
  let Φ : (Fin (({i} : Finset (Fin m)).card * n) → F) ≃ (Fin n → F) :=
    LinearEquiv.funCongrLeft F F e.symm
  have hemb : ({i} : Finset (Fin m)).orderEmbOfFin rfl ⟨0, by simp⟩ = i :=
    Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem {i} rfl ⟨0, by simp⟩)
  have hej : ∀ j : Fin n, e.symm j = finProdFinEquiv (⟨0, by simp⟩, j) := fun j ↦
    Fin.ext (by simp [e])
  have hmem : ∀ y, Φ y ∈ C.map (blockProj F m n i) ↔ y ∈ subBlockCodeFinset C {i} := by
    intro y; rw [Submodule.mem_map, mem_subBlockCodeFinset]
    refine exists_congr fun w ↦ and_congr_right fun _ ↦ ⟨fun hw s j ↦ ?_, fun hw ↦ ?_⟩
    · have hs' : s = ⟨0, by simp⟩ := Fin.ext (by have := s.2; simp at this; omega)
      subst hs'; rw [hemb]; simpa [Φ, hej j] using congrFun hw j
    · ext j; simpa [Φ, hej j, hemb] using hw ⟨0, by simp⟩ j
  rw [Set.hammingMinDist_def, Set.hammingMinDist_def]; congr 1; ext d; constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨Φ x, (hmem x).mpr hx, Φ y, (hmem y).mpr hy, Φ.injective.ne hxy,
      hammingDist_comp_right e.symm x y⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    exact ⟨Φ.symm u, (hmem (Φ.symm u)).mp (by simpa using hu),
      Φ.symm v, (hmem (Φ.symm v)).mp (by simpa using hv), Φ.symm.injective.ne huv,
      (hammingDist_comp_right e.symm (Φ.symm u) (Φ.symm v)).symm⟩

/-- For `1 ≤ m`, `subHammingMinDist C 1` equals the minimum of the single-block minimum Hamming
distances `(C.map (blockProj F m n i)).hammingMinDist`. -/
theorem subHammingMinDist_one {F : Type*} [Semiring F] [DecidableEq F] {m n : ℕ}
    (hm : 1 ≤ m) (C : TauCeti.LinearCode F (Fin (m * n))) :
    subHammingMinDist C 1 =
      (Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        fun i ↦ (C.map (blockProj F m n i) : Set (Fin n → F)).hammingMinDist := by
  have hne : ((Finset.univ : Finset (Fin m)).powersetCard 1).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hm)
  rw [subHammingMinDist_def]; dsimp only
  split_ifs
  refine le_antisymm (Finset.le_inf' _ _ fun i _ ↦ ?_) (Finset.le_inf' _ _ fun T hT ↦ ?_)
  · exact (Finset.inf'_le _ (Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_singleton i⟩)).trans_eq
      (hammingMinDist_subBlockCodeFinset_singleton C i)
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hT).2
    exact (Finset.inf'_le _ (Finset.mem_univ i)).trans_eq
      (hammingMinDist_subBlockCodeFinset_singleton C i).symm

/-- For `1 ≤ m`, `subBlockMinDist C 1` equals the minimum of the single-block minimum Hamming
distances `(C.map (blockProj F m n i)).hammingMinDist`. -/
theorem subBlockMinDist_one {F : Type*} [Semiring F] [DecidableEq F] {m n : ℕ}
    (hm : 1 ≤ m) (C : TauCeti.LinearCode F (Fin (m * n))) :
    subBlockMinDist C 1 =
      (Finset.univ : Finset (Fin m)).inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩
        fun i ↦ (C.map (blockProj F m n i) : Set (Fin n → F)).hammingMinDist := by
  have hne : ((Finset.univ : Finset (Fin m)).powersetCard 1).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using hm)
  have h1 : subBlockMinDist C 1 = subHammingMinDist C 1 := by
    rw [subBlockMinDist_def, subHammingMinDist_def]; dsimp only
    split_ifs
    exact Finset.inf'_congr hne rfl fun T hT ↦ by
      have hcard : T.card = 1 := (Finset.mem_powersetCard.mp hT).2
      let e : Fin (T.card * n) ≃ Fin (1 * n) := finCongr (by rw [hcard])
      rw [blockMinDist_def, Set.hammingMinDist_def]; congr 1; ext d
      refine exists_congr fun x ↦ and_congr_right fun _ ↦
        exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
      have he : ∀ (s : Fin T.card) (i : Fin n),
          e.symm (finProdFinEquiv (⟨s.1, by omega⟩, i)) = finProdFinEquiv (s, i) := fun s i ↦
        Fin.ext (by simp [e])
      have hbd : blockDist T.card n x y = blockDist 1 n (x ∘ e.symm) (y ∘ e.symm) := by
        rw [blockDist_def, blockDist_def]; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨s, hs⟩ ↦ ⟨⟨s.1, by omega⟩, by simpa [he s i] using hs⟩,
          fun ⟨s, hs⟩ ↦ ⟨⟨s.1, by omega⟩, by simpa [he ⟨s.1, by omega⟩ i] using hs⟩⟩
      rw [hbd, blockDist_one_eq_hammingDist, hammingDist_comp_right e.symm x y]
  exact h1.trans (subHammingMinDist_one hm C)

private def univBlockEquiv (m n : ℕ) :
    Fin ((Finset.univ : Finset (Fin m)).card * n) ≃ Fin (m * n) :=
  finProdFinEquiv.symm.trans
    ((Equiv.prodCongr (Fin.castOrderIso (by simp : (Finset.univ : Finset (Fin m)).card = m)).toEquiv
      (Equiv.refl (Fin n))).trans finProdFinEquiv)

private lemma univBlockEquiv_symm_apply (m n : ℕ) (r : Fin m) (i : Fin n) :
    (univBlockEquiv m n).symm (finProdFinEquiv (r, i)) = finProdFinEquiv (⟨r.1, by simp⟩, i) := by
  dsimp only [univBlockEquiv, Equiv.symm_trans_apply, Equiv.prodCongr_symm,
    Equiv.prodCongr_apply, Equiv.refl_symm, Equiv.refl_apply]
  rw [Equiv.symm_apply_apply]; rfl

private lemma orderEmbOfFin_univ_val {m : ℕ} (s : Fin (Finset.univ : Finset (Fin m)).card) :
    ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl s).1 = s.1 := by
  let f := (Finset.univ : Finset (Fin m)).orderEmbOfFin rfl
  have hle : ∀ (k : ℕ) (hk : k < (Finset.univ : Finset (Fin m)).card), k ≤ (f ⟨k, hk⟩).1 := by
    intro k; induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk; have hk0 : k < (Finset.univ : Finset (Fin m)).card := by omega
      have hprev := ih hk0
      have hlt : f ⟨k, hk0⟩ < f ⟨k + 1, hk⟩ := f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
      omega
  have hge : ∀ (d k : ℕ) (hk : k < (Finset.univ : Finset (Fin m)).card),
      m - 1 - k ≤ d → (f ⟨k, hk⟩).1 ≤ k := by
    intro d; induction d with
    | zero =>
      intro k hk hd; have h1 := (f ⟨k, hk⟩).2; have h2 : k < m := by simpa using hk
      have h3 := hle k hk; omega
    | succ d ih =>
      intro k hk hd; have hk_m : k < m := by simpa using hk
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_m) with hk1 | hk1
      · have h1 := (f ⟨k, hk⟩).2; omega
      · have hk1' : k + 1 < (Finset.univ : Finset (Fin m)).card := by simpa using hk1
        have ih1 := ih (k + 1) hk1' (by omega)
        have hlt : f ⟨k, hk⟩ < f ⟨k + 1, hk1'⟩ :=
          f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
        omega
  exact le_antisymm (hge m s.1 s.2 (by omega)) (hle s.1 s.2)

private lemma mem_subBlockCodeFinset_univ {F : Type*} [Semiring F] {m n : ℕ}
    (C : TauCeti.LinearCode F (Fin (m * n)))
    (y : Fin ((Finset.univ : Finset (Fin m)).card * n) → F) :
    y ∈ subBlockCodeFinset C Finset.univ ↔ y ∘ (univBlockEquiv m n).symm ∈ C := by
  rw [mem_subBlockCodeFinset]; constructor
  · rintro ⟨w, hw, hwy⟩; convert hw using 1; ext idx
    rcases hpi : finProdFinEquiv.symm idx with ⟨r, i⟩; rw [eq_finProdFinEquiv_of_symm_eq hpi]
    have hr : (Finset.univ : Finset (Fin m)).orderEmbOfFin rfl ⟨r.1, by simp⟩ = r :=
      Fin.ext (orderEmbOfFin_univ_val ⟨r.1, by simp⟩)
    have h1 := hwy ⟨r.1, by simp⟩ i; rw [hr] at h1
    rw [Function.comp_apply, univBlockEquiv_symm_apply]; exact h1.symm
  · intro hy; refine ⟨y ∘ (univBlockEquiv m n).symm, hy, fun s i ↦ ?_⟩
    have hr : (Finset.univ : Finset (Fin m)).orderEmbOfFin rfl s =
        ⟨s.1, Nat.lt_of_lt_of_eq s.2 (by simp)⟩ := Fin.ext (orderEmbOfFin_univ_val s)
    rw [hr, Function.comp_apply, univBlockEquiv_symm_apply]

/-- At `r = m`, `subBlockMinDist C m = blockMinDist m n C`. -/
theorem subBlockMinDist_self {F : Type*} [Semiring F] [DecidableEq F] {m n : ℕ}
    (C : TauCeti.LinearCode F (Fin (m * n))) :
    subBlockMinDist C m = blockMinDist m n (C : Set (Fin (m * n) → F)) := by
  have hpow : (Finset.univ : Finset (Fin m)).powersetCard m = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin m))
  have hne : ((Finset.univ : Finset (Fin m)).powersetCard m).Nonempty := by simp [hpow]
  rw [subBlockMinDist_def]; dsimp only
  split_ifs
  simp_rw [hpow, Finset.inf'_singleton]
  let e := univBlockEquiv m n
  have hdist : ∀ x y : Fin ((Finset.univ : Finset (Fin m)).card * n) → F,
      blockDist (Finset.univ : Finset (Fin m)).card n x y =
        blockDist m n (x ∘ e.symm) (y ∘ e.symm) := fun x y ↦ by
    rw [blockDist_def, blockDist_def]; congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨s, hs⟩ ↦ ⟨⟨s.1, Nat.lt_of_lt_of_eq s.2 (by simp)⟩, ?_⟩,
      fun ⟨r, hr⟩ ↦ ⟨⟨r.1, by simp⟩, ?_⟩⟩
    · rw [Function.comp_apply, Function.comp_apply, univBlockEquiv_symm_apply]; exact hs
    · rw [Function.comp_apply, Function.comp_apply, univBlockEquiv_symm_apply] at hr; exact hr
  rw [blockMinDist_def, blockMinDist_def]; congr 1; ext d; constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x ∘ e.symm, (mem_subBlockCodeFinset_univ C x).mp hx,
      y ∘ e.symm, (mem_subBlockCodeFinset_univ C y).mp hy, fun h ↦ hxy (funext fun k ↦ by
        have hk := congrFun h (e k); dsimp only [Function.comp_apply] at hk
        rwa [e.symm_apply_apply] at hk), (hdist x y).symm⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    have hue : (u ∘ e) ∘ e.symm = u := funext fun k ↦ congrArg u (e.apply_symm_apply k)
    have hve : (v ∘ e) ∘ e.symm = v := funext fun k ↦ congrArg v (e.apply_symm_apply k)
    refine ⟨u ∘ e, (mem_subBlockCodeFinset_univ C (u ∘ e)).mpr (by
        change (u ∘ e) ∘ e.symm ∈ C; rwa [hue]),
      v ∘ e, (mem_subBlockCodeFinset_univ C (v ∘ e)).mpr (by
        change (v ∘ e) ∘ e.symm ∈ C; rwa [hve]),
      fun h ↦ huv (funext fun k ↦ by
        have hk := congrFun h (e.symm k); dsimp only [Function.comp_apply] at hk
        rwa [e.apply_symm_apply] at hk), ?_⟩
    rw [hdist (u ∘ e) (v ∘ e), hue, hve]

/-- At `r = m`, `subHammingMinDist C m = (C : Set (Fin (m * n) → F)).hammingMinDist`. -/
theorem subHammingMinDist_self {F : Type*} [Semiring F] [DecidableEq F] {m n : ℕ}
    (C : TauCeti.LinearCode F (Fin (m * n))) :
    subHammingMinDist C m = (C : Set (Fin (m * n) → F)).hammingMinDist := by
  have hpow : (Finset.univ : Finset (Fin m)).powersetCard m = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin m))
  have hne : ((Finset.univ : Finset (Fin m)).powersetCard m).Nonempty := by simp [hpow]
  rw [subHammingMinDist_def]; dsimp only
  split_ifs
  simp_rw [hpow, Finset.inf'_singleton]
  let e := univBlockEquiv m n
  rw [Set.hammingMinDist_def, Set.hammingMinDist_def]; congr 1; ext d; constructor
  · rintro ⟨x, hx, y, hy, hxy, rfl⟩
    exact ⟨x ∘ e.symm, (mem_subBlockCodeFinset_univ C x).mp hx,
      y ∘ e.symm, (mem_subBlockCodeFinset_univ C y).mp hy, fun h ↦ hxy (funext fun k ↦ by
        have hk := congrFun h (e k); dsimp only [Function.comp_apply] at hk
        rwa [e.symm_apply_apply] at hk), hammingDist_comp_right e.symm x y⟩
  · rintro ⟨u, hu, v, hv, huv, rfl⟩
    have hue : (u ∘ e) ∘ e.symm = u := funext fun k ↦ congrArg u (e.apply_symm_apply k)
    have hve : (v ∘ e) ∘ e.symm = v := funext fun k ↦ congrArg v (e.apply_symm_apply k)
    exact ⟨u ∘ e, (mem_subBlockCodeFinset_univ C (u ∘ e)).mpr (by
        change (u ∘ e) ∘ e.symm ∈ C; rwa [hue]),
      v ∘ e, (mem_subBlockCodeFinset_univ C (v ∘ e)).mpr (by
        change (v ∘ e) ∘ e.symm ∈ C; rwa [hve]),
      fun h ↦ huv (funext fun k ↦ by
        have hk := congrFun h (e.symm k); dsimp only [Function.comp_apply] at hk
        rwa [e.apply_symm_apply] at hk), hammingDist_comp_right e u v⟩

private lemma blockProj_vecMul_typeIGRC {F : Type*} [Semiring F] {k m n : ℕ}
    (u : Fin k → F) (G : Matrix (Fin k) (Fin n) F)
    (A : Fin m → Matrix (Fin n) (Fin n) F) (i : Fin m) :
    blockProj F m n i (u ᵥ* typeIGRCGenMatrix G A) = (u ᵥ* G) ᵥ* A i := by
  ext j; rw [blockProj_apply, Matrix.vecMul_vecMul]; simp [Matrix.vecMul_apply, dotProduct]

/-- For `1 ≤ m` and `IsTypeIGRC A`, `subBlockMinDist (typeIGRCCode G A) 1` equals the minimum
Hamming distance of `G.generatedBy`. -/
theorem subBlockMinDist_one_typeIGRC {F : Type*} [Field F] [DecidableEq F] {k m n : ℕ}
    (hm : 1 ≤ m) (G : Matrix (Fin k) (Fin n) F)
    {A : Fin m → Matrix (Fin n) (Fin n) F} (hA : IsTypeIGRC A) :
    subBlockMinDist (typeIGRCCode G A) 1 = (G.generatedBy : Set (Fin n → F)).hammingMinDist := by
  rw [subBlockMinDist_one hm]
  have hblk : ∀ i : Fin m,
      ((typeIGRCCode G A).map (blockProj F m n i) : Set (Fin n → F)).hammingMinDist =
        (G.generatedBy : Set (Fin n → F)).hammingMinDist := by
    intro i; obtain ⟨σ, hσ⟩ := (isPermMatrix_def _).mp (((isTypeIGRC_def _).mp hA).2 i)
    have hmap : (typeIGRCCode G A).map (blockProj F m n i) =
        TauCeti.reindex G.generatedBy σ.symm := by
      ext x; rw [Submodule.mem_map, TauCeti.mem_reindex]; constructor
      · rintro ⟨w, hw, rfl⟩; obtain ⟨u, rfl⟩ := mem_typeIGRCCode.mp hw
        refine ⟨u ᵥ* G, Matrix.mem_generatedBy_iff.mpr ⟨u, rfl⟩, fun j ↦ ?_⟩
        rw [blockProj_vecMul_typeIGRC, hσ, Matrix.vecMul_permMatrix]; rfl
      · rintro ⟨c, hc, hcx⟩; obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hc
        refine ⟨u ᵥ* typeIGRCGenMatrix G A, mem_typeIGRCCode.mpr ⟨u, rfl⟩, ?_⟩; ext j
        rw [blockProj_vecMul_typeIGRC, hσ, Matrix.vecMul_permMatrix]; exact hcx j
    rw [hmap, TauCeti.hammingMinDist_reindex]
  exact le_antisymm (Finset.inf'_le_of_le _ (Finset.mem_univ ⟨0, hm⟩) (hblk ⟨0, hm⟩).le)
    (Finset.le_inf' _ _ fun i _ ↦ (hblk i).ge)

private lemma blockProj_vecMul_typeIIGRC {F : Type*} [Semiring F] {k m n : ℕ}
    (u : Fin k → F) (G : Matrix (Fin k) (Fin n) F)
    (B : Fin m → Matrix (Fin k) (Fin k) F) (i : Fin m) :
    blockProj F m n i (u ᵥ* typeIIGRCGenMatrix G B) = (u ᵥ* B i) ᵥ* G := by
  ext j; rw [blockProj_apply, Matrix.vecMul_vecMul]; simp [Matrix.vecMul_apply, dotProduct]

/-- For `1 ≤ m` and `IsTypeIIGRC B`, `subHammingMinDist (typeIIGRCCode G B) 1` equals the
minimum Hamming distance of `G.generatedBy`. -/
theorem subHammingMinDist_one_typeIIGRC {F : Type*} [Field F] [DecidableEq F] {k m n : ℕ}
    (hm : 1 ≤ m) (G : Matrix (Fin k) (Fin n) F)
    {B : Fin m → Matrix (Fin k) (Fin k) F} (hB : IsTypeIIGRC B) :
    subHammingMinDist (typeIIGRCCode G B) 1 = (G.generatedBy : Set (Fin n → F)).hammingMinDist := by
  rw [subHammingMinDist_one hm]
  have hblk : ∀ i : Fin m,
      ((typeIIGRCCode G B).map (blockProj F m n i) : Set (Fin n → F)).hammingMinDist =
        (G.generatedBy : Set (Fin n → F)).hammingMinDist := by
    intro i; obtain ⟨U, hU⟩ := ((isTypeIIGRC_def _).mp hB).2 i
    have hmap : (typeIIGRCCode G B).map (blockProj F m n i) = G.generatedBy := by
      ext x; rw [Submodule.mem_map, Matrix.mem_generatedBy_iff]; constructor
      · rintro ⟨w, hw, rfl⟩; obtain ⟨u, rfl⟩ := mem_typeIIGRCCode.mp hw
        exact ⟨u ᵥ* B i, (blockProj_vecMul_typeIIGRC u G B i).symm⟩
      · rintro ⟨u, rfl⟩; let v : Fin k → F := u ᵥ* (↑U⁻¹ : Matrix (Fin k) (Fin k) F)
        refine ⟨v ᵥ* typeIIGRCGenMatrix G B, mem_typeIIGRCCode.mpr ⟨v, rfl⟩, ?_⟩
        rw [blockProj_vecMul_typeIIGRC]
        have hv : v ᵥ* B i = u := by
          dsimp [v]; rw [Matrix.vecMul_vecMul, ← hU, Units.inv_mul, Matrix.vecMul_one]
        rw [hv]
    rw [hmap]
  exact le_antisymm (Finset.inf'_le_of_le _ (Finset.mem_univ ⟨0, hm⟩) (hblk ⟨0, hm⟩).le)
    (Finset.le_inf' _ _ fun i _ ↦ (hblk i).ge)

/-- For `1 ≤ m` and `IsTypeIIGRC B`, `subBlockMinDist (typeIIGRCCode G B) 1` equals the minimum
Hamming distance of `G.generatedBy`. -/
theorem subBlockMinDist_one_typeIIGRC {F : Type*} [Field F] [DecidableEq F] {k m n : ℕ}
    (hm : 1 ≤ m) (G : Matrix (Fin k) (Fin n) F)
    {B : Fin m → Matrix (Fin k) (Fin k) F} (hB : IsTypeIIGRC B) :
    subBlockMinDist (typeIIGRCCode G B) 1 = (G.generatedBy : Set (Fin n → F)).hammingMinDist := by
  have h1 : subBlockMinDist (typeIIGRCCode G B) 1 = subHammingMinDist (typeIIGRCCode G B) 1 := by
    rw [subBlockMinDist_one hm, subHammingMinDist_one hm]
  exact h1.trans (subHammingMinDist_one_typeIIGRC hm G hB)

end HierarchyReductions

/-! ### 2. Multi-round combinatorial decoding, Table I counts, and Chase majority voting -/

section MultiRoundDecoding

/-- **Unique block-error correction** (Section II, line 260): any received word within block
distance `≤ (blockMinDist m n C - 1) / 2` of a codeword `c ∈ C` (`1 ≤ blockMinDist m n C`) has `c`
as its unique closest codeword in `C` within that radius. -/
theorem blockDist_unique_decoding {F : Type*} [DecidableEq F] {m n : ℕ}
    {C : Set (Fin (m * n) → F)} (hd : 1 ≤ blockMinDist m n C)
    {c₁ c₂ z : Fin (m * n) → F} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C)
    (hz₁ : blockDist m n z c₁ ≤ (blockMinDist m n C - 1) / 2)
    (hz₂ : blockDist m n z c₂ ≤ (blockMinDist m n C - 1) / 2) : c₁ = c₂ := by
  by_contra hne
  have hmin : blockMinDist m n C ≤ blockDist m n c₁ c₂ := blockMinDist_le hc₁ hc₂ hne
  have htri : blockDist m n c₁ c₂ ≤ blockDist m n z c₁ + blockDist m n z c₂ := by
    rw [blockDist_comm m n z c₁]; exact blockDist_triangle m n c₁ z c₂
  omega

/-- **Block-error detection** (Section II, line 260): if `1 ≤ blockWeight m n e` and
`blockWeight m n e ≤ blockMinDist m n C - 1`, then `c + e ∉ C` for every `c ∈ C`. -/
theorem blockWeight_error_detection {F : Type*} [Ring F] [DecidableEq F] {m n : ℕ}
    {C : TauCeti.LinearCode F (Fin (m * n))} {c e : Fin (m * n) → F} (hc : c ∈ C)
    (he_pos : 1 ≤ blockWeight m n e)
    (he_lt : blockWeight m n e ≤ blockMinDist m n (C : Set (Fin (m * n) → F)) - 1) :
    c + e ∉ C := by
  intro hce
  have he_mem : e ∈ C := by simpa using C.sub_mem hce hc
  have he_ne : e ≠ 0 := (blockWeight_pos_iff m n).mp he_pos
  have hle := blockMinDist_le_blockWeight he_mem he_ne
  omega

/-- **Sub-block column-error unique decoding** (Section III.A, line 541): for any `r`-subset `T`
of `[m]` (`1 ≤ subBlockMinDist C r`), up to `(subBlockMinDist C r - 1) / 2` column errors in the
`r` rows `T` uniquely determine the sub-block codeword `c^T ∈ subBlockCodeFinset C T`. -/
theorem subBlockCodeFinset_unique_decoding {F : Type*} [Semiring F] [DecidableEq F] {m n r : ℕ}
    {C : TauCeti.LinearCode F (Fin (m * n))} {T : Finset (Fin m)} (hT : T.card = r)
    (hd : 1 ≤ subBlockMinDist C r) {c₁ c₂ z : Fin (T.card * n) → F}
    (hc₁ : c₁ ∈ subBlockCodeFinset C T) (hc₂ : c₂ ∈ subBlockCodeFinset C T)
    (hz₁ : blockDist T.card n z c₁ ≤ (subBlockMinDist C r - 1) / 2)
    (hz₂ : blockDist T.card n z c₂ ≤ (subBlockMinDist C r - 1) / 2) : c₁ = c₂ := by
  have hle := subBlockMinDist_le C hT
  exact blockDist_unique_decoding (hd.trans hle) hc₁ hc₂
    (hz₁.trans (Nat.div_le_div_right (Nat.sub_le_sub_right hle 1)))
    (hz₂.trans (Nat.div_le_div_right (Nat.sub_le_sub_right hle 1)))

/-- **Sub-Hamming symbol-error unique decoding** (Section III.A, line 542): for any `r`-subset `T`
of `[m]` (`1 ≤ subHammingMinDist C r`), up to `(subHammingMinDist C r - 1) / 2` symbol errors in
the `r` rows `T` uniquely determine `c^T ∈ subBlockCodeFinset C T`. -/
theorem subBlockCodeFinset_hamming_unique_decoding {F : Type*} [Semiring F] [DecidableEq F]
    {m n r : ℕ} {C : TauCeti.LinearCode F (Fin (m * n))} {T : Finset (Fin m)} (hT : T.card = r)
    (hd : 1 ≤ subHammingMinDist C r) {c₁ c₂ z : Fin (T.card * n) → F}
    (hc₁ : c₁ ∈ subBlockCodeFinset C T) (hc₂ : c₂ ∈ subBlockCodeFinset C T)
    (hz₁ : hammingDist z c₁ ≤ (subHammingMinDist C r - 1) / 2)
    (hz₂ : hammingDist z c₂ ≤ (subHammingMinDist C r - 1) / 2) : c₁ = c₂ := by
  by_contra hne
  have hle := (subHammingMinDist_le C hT).trans (Set.hammingMinDist_le hc₁ hc₂ hne)
  have htri : hammingDist c₁ c₂ ≤ hammingDist z c₁ + hammingDist z c₂ := by
    rw [hammingDist_comm z c₁]; exact hammingDist_triangle c₁ z c₂
  omega

/-- **Table I error-pattern family counts** (Section III.A, lines 546–568): across `[m]` (`1 ≤ m`),
there are `m` single-row (`|T| = 1`) subsets and `2 ^ m - m - 1` multi-row (`2 ≤ |T| ≤ m`) subsets,
giving `2 ^ m` total pattern families for Type-I GRCs (with Chase Combining) and
`2 ^ (m + 1) - m - 2` total pattern families for Type-II GRCs (`2 ^ m - 1` Hamming +
`2 ^ m - m - 1` multi-row block). -/
theorem correctable_pattern_types_counts {m : ℕ} (hm : 1 ≤ m) :
    ((Finset.univ : Finset (Fin m)).powerset.filter fun T ↦ T.card = 1).card = m ∧
      ((Finset.univ : Finset (Fin m)).powerset.filter fun T ↦ 2 ≤ T.card).card =
        2 ^ m - m - 1 ∧
      m + (2 ^ m - m - 1) + 1 = 2 ^ m ∧
      (2 ^ m - 1) + (2 ^ m - m - 1) = 2 ^ (m + 1) - m - 2 := by
  have hcard1 : ((Finset.univ : Finset (Fin m)).powerset.filter fun T ↦ T.card = 1).card = m := by
    have heq : ((Finset.univ : Finset (Fin m)).powerset.filter fun T ↦ T.card = 1) =
        (Finset.univ : Finset (Fin m)).powersetCard 1 := by
      ext T; rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset]
    rw [heq]; simp
  have hcard0 : ((Finset.univ : Finset (Fin m)).powerset.filter fun T ↦ T.card = 0).card = 1 := by
    have heq : ((Finset.univ : Finset (Fin m)).powerset.filter fun T ↦ T.card = 0) =
        (Finset.univ : Finset (Fin m)).powersetCard 0 := by
      ext T; rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_powerset]
    rw [heq]; simp
  have hpart : (Finset.univ : Finset (Fin m)).powerset.card =
      ((Finset.univ : Finset (Fin m)).powerset.filter fun T ↦ T.card < 2).card +
        ((Finset.univ : Finset (Fin m)).powerset.filter fun T ↦ 2 ≤ T.card).card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)).powerset)
      (fun T : Finset (Fin m) ↦ T.card < 2)
    simpa only [not_lt] using h.symm
  have hlt2 : ((Finset.univ : Finset (Fin m)).powerset.filter fun T ↦ T.card < 2) =
      ((Finset.univ : Finset (Fin m)).powerset.filter fun T ↦ T.card = 0) ∪
        ((Finset.univ : Finset (Fin m)).powerset.filter fun T ↦ T.card = 1) := by
    ext T; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · rintro ⟨h1, h2⟩; rcases (by omega : T.card = 0 ∨ T.card = 1) with h0 | h1'
      · exact Or.inl ⟨h1, h0⟩
      · exact Or.inr ⟨h1, h1'⟩
    · rintro (⟨h1, h0⟩ | ⟨h1, h1'⟩) <;> exact ⟨h1, by omega⟩
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin m)).powerset.filter fun T ↦ T.card = 0)
      ((Finset.univ : Finset (Fin m)).powerset.filter fun T ↦ T.card = 1) := by
    rw [Finset.disjoint_filter]; intro _ _ h0 h1; omega
  rw [hlt2, Finset.card_union_of_disjoint hdisj, hcard0, hcard1, Finset.card_powerset,
    Finset.card_univ, Fintype.card_fin] at hpart
  have hpow_gt : m < 2 ^ m := Nat.lt_two_pow_self
  have hpow_succ : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
  have hm_pos : 0 < m := hm
  exact ⟨hcard1, by omega, by omega, by omega⟩

/-- Binary hard-decision Chase Combining (majority vote across `m` aligned rows, Section III.B
Example 1, lines 725–735): outputs `1` if more than half of the `m` entries in column `j` equal `1`,
and `0` otherwise. -/
@[expose]
def chaseMajorityVote {m n : ℕ} (Z : Fin m → Fin n → ZMod 2) : Fin n → ZMod 2 :=
  fun j ↦ if m < 2 * (Finset.univ.filter fun r : Fin m ↦ Z r j = 1).card then 1 else 0

/-- **Partial column-error recovery** (Section III.B, lines 726–735): if column `j` of the aligned
received array `Z` differs from `c j` in strictly fewer than `m / 2` rows (`2 * err < m`, a
*partial column-error*), then `chaseMajorityVote Z j = c j`. -/
theorem chaseMajorityVote_eq_of_two_mul_lt {m n : ℕ} (Z : Fin m → Fin n → ZMod 2)
    (c : Fin n → ZMod 2) (j : Fin n)
    (herr : 2 * (Finset.univ.filter fun r : Fin m ↦ Z r j ≠ c j).card < m) :
    chaseMajorityVote Z j = c j := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    (fun r : Fin m ↦ Z r j = 1)
  rw [Finset.card_univ, Fintype.card_fin] at hpart
  have hbinary : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦ by
    fin_cases x
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hbinary (c j) with hcj | hcj
  · have hsub : (Finset.univ.filter fun r : Fin m ↦ Z r j = 1) ⊆
        (Finset.univ.filter fun r : Fin m ↦ Z r j ≠ c j) := by
      intro r hr; rw [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, by rw [hr.2, hcj]; decide⟩
    have hle := Finset.card_le_card hsub
    rw [chaseMajorityVote, hcj]
    split_ifs with hgt
    · omega
    · rfl
  · have hsub : (Finset.univ.filter fun r : Fin m ↦ ¬ Z r j = 1) ⊆
        (Finset.univ.filter fun r : Fin m ↦ Z r j ≠ c j) := by
      intro r hr; rw [Finset.mem_filter] at hr ⊢
      exact ⟨hr.1, by rw [hcj]; exact hr.2⟩
    have hle := Finset.card_le_card hsub
    rw [chaseMajorityVote, hcj]
    split_ifs with hgt
    · rfl
    · omega

/-- **Chase majority-voting unique recovery** (Section III.B, lines 726–735): if at most
`((C : Set _).hammingMinDist - 1) / 2` columns of `Z` suffer majority column-errors (`m ≤ 2 * err`)
relative to `c ∈ C` (`1 ≤ (C : Set _).hammingMinDist`), then `chaseMajorityVote Z` lies within the
unique-decoding Hamming ball around `c` and uniquely determines `c`. -/
theorem chaseMajorityVote_unique_decoding {m n : ℕ} {C : Set (Fin n → ZMod 2)}
    (hd : 1 ≤ C.hammingMinDist) {c c' : Fin n → ZMod 2} (hc : c ∈ C) (hc' : c' ∈ C)
    (Z : Fin m → Fin n → ZMod 2)
    (hmaj : (Finset.univ.filter fun j : Fin n ↦
      m ≤ 2 * (Finset.univ.filter fun r : Fin m ↦ Z r j ≠ c j).card).card ≤
        (C.hammingMinDist - 1) / 2)
    (hc'_close : hammingDist (chaseMajorityVote Z) c' ≤ (C.hammingMinDist - 1) / 2) :
    c' = c := by
  have hsub : (Finset.univ.filter fun j : Fin n ↦ chaseMajorityVote Z j ≠ c j) ⊆
      (Finset.univ.filter fun j : Fin n ↦
        m ≤ 2 * (Finset.univ.filter fun r : Fin m ↦ Z r j ≠ c j).card) := by
    intro j hj; rw [Finset.mem_filter] at hj ⊢; refine ⟨hj.1, ?_⟩
    by_contra hlt; push Not at hlt
    exact hj.2 (chaseMajorityVote_eq_of_two_mul_lt Z c j hlt)
  have hdist_c : hammingDist (chaseMajorityVote Z) c ≤ (C.hammingMinDist - 1) / 2 :=
    (Finset.card_le_card hsub).trans hmaj
  by_contra hne
  have hmin := Set.hammingMinDist_le hc' hc hne
  have htri : hammingDist c' c ≤
      hammingDist (chaseMajorityVote Z) c' + hammingDist (chaseMajorityVote Z) c := by
    rw [hammingDist_comm (chaseMajorityVote Z) c']
    exact hammingDist_triangle c' (chaseMajorityVote Z) c
  omega

end MultiRoundDecoding

/-! ### 3. Intended-domain non-vacuity witnesses -/

section ConcreteWitnesses

private lemma hammingMinDist_generatedBy_eq {k n : ℕ} [NeZero k]
    (G : Matrix (Fin k) (Fin n) (ZMod 2)) (d : ℕ) (h0 : G.row 0 ≠ 0)
    (hd1 : hammingNorm (G.row 0) = d)
    (hd2 : ∀ u : Fin k → ZMod 2, u ≠ 0 → d ≤ hammingNorm (u ᵥ* G)) :
    (G.generatedBy : Set (Fin n → ZMod 2)).hammingMinDist = d := by
  have hne : G.generatedBy.toAddSubgroup ≠ ⊥ := fun hbot ↦ by
    have hm : G.row 0 ∈ G.generatedBy := Matrix.row_mem_generatedBy G 0
    rw [← Submodule.mem_toAddSubgroup, hbot, AddSubgroup.mem_bot] at hm; exact h0 hm
  refine le_antisymm ((Set.hammingMinDist_le_hammingNorm G.generatedBy.zero_mem
    (Matrix.row_mem_generatedBy G 0) h0).trans_eq hd1)
    ((Set.le_hammingMinDist_iff_hammingNorm hne).mpr fun x hx hx0 ↦ ?_)
  obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp (hx : x ∈ G.generatedBy)
  exact hd2 u (fun h ↦ hx0 (by simp [h]))

private lemma blockMinDist_generatedBy_eq {k m n : ℕ} [NeZero k]
    (M : Matrix (Fin k) (Fin (m * n)) (ZMod 2)) (d : ℕ) (hne : M.generatedBy ≠ ⊥)
    (h0 : M.row 0 ≠ 0) (hd1 : blockWeight m n (M.row 0) = d)
    (hd2 : ∀ u : Fin k → ZMod 2, u ≠ 0 → d ≤ blockWeight m n (u ᵥ* M)) :
    blockMinDist m n (M.generatedBy : Set (Fin (m * n) → ZMod 2)) = d := by
  refine le_antisymm (((le_blockMinDist_iff_blockWeight hne).mp le_rfl _
    (Matrix.row_mem_generatedBy M 0) h0).trans_eq hd1)
    ((le_blockMinDist_iff_blockWeight hne).mpr fun w hw hw0 ↦ ?_)
  obtain ⟨u, rfl⟩ := Matrix.mem_generatedBy_iff.mp hw
  exact hd2 u (fun h ↦ hw0 (by simp [h]))

private def witnessB₁ : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 0 => 1
    | 2, 1 => 1
    | _, _ => 0

private def witnessB₁Inv : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 2 => 1
    | 1, 0 => 1
    | 2, 1 => 1
    | _, _ => 0

private lemma isRegularTypeIIGRC_witnessB :
    IsRegularTypeIIGRC (fun r : Fin 2 ↦ witnessB₁ ^ r.1) := by
  have hmul1 : witnessB₁ * witnessB₁Inv = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hmul2 : witnessB₁Inv * witnessB₁ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hu : IsUnit witnessB₁ := ⟨⟨witnessB₁, witnessB₁Inv, hmul1, hmul2⟩, rfl⟩
  rw [isRegularTypeIIGRC_def, isTypeIIGRC_def]
  exact ⟨⟨fun _ ↦ by simp, fun r ↦ hu.pow r.1⟩, witnessB₁, hu, fun _ ↦ rfl⟩

private lemma isNonDegenerateTypeIIGRC_witnessB :
    IsNonDegenerateTypeIIGRC (fun r : Fin 2 ↦ witnessB₁ ^ r.1) := by
  rw [isNonDegenerateTypeIIGRC_def, Fintype.linearIndependent_iff]
  intro g hg
  have h00 : g 0 = 0 := by simpa [Fin.sum_univ_two, witnessB₁] using congrFun (congrFun hg 0) 0
  have h01 : g 1 = 0 := by simpa [Fin.sum_univ_two, witnessB₁] using congrFun (congrFun hg 0) 1
  intro i; fin_cases i
  · exact h00
  · exact h01

private lemma witnessB_pow_eq :
    (fun r : Fin 2 ↦ witnessB₁ ^ r.1) = fun r : Fin 2 ↦ if r.1 = 0 then 1 else witnessB₁ := by
  ext r i j; fin_cases r <;> simp

private lemma linearIndependent_row_of_left_id {F : Type*} [Ring F] {k n : ℕ} (hk : k ≤ n)
    (G : Matrix (Fin k) (Fin n) F)
    (hid : ∀ i j : Fin k, G i ⟨j.1, by omega⟩ = if i = j then 1 else 0) :
    LinearIndependent F G.row := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have hj := congrFun hg ⟨j.1, by omega⟩
  simpa [Matrix.row_apply, hid] using hj

private lemma zmod2_eq_ite_beq (x : ZMod 2) : x = if (x == 1) then 1 else 0 := by
  fin_cases x <;> rfl

private lemma zmod2_beq_one_eq_false_iff (x : ZMod 2) : (x == 1) = false ↔ x = 0 := by
  revert x; decide

private lemma forall_fin2_ne_zero_zmod2 {P : (Fin 2 → ZMod 2) → Prop}
    (h : ∀ b₀ b₁ : Bool, (b₀ || b₁) = true →
      P (fun i ↦ if i.1 = 0 then (if b₀ then 1 else 0) else (if b₁ then 1 else 0))) :
    ∀ u : Fin 2 → ZMod 2, u ≠ 0 → P u := by
  intro u hu
  have heq : u = fun i ↦
      if i.1 = 0 then (if u 0 == 1 then 1 else 0) else (if u 1 == 1 then 1 else 0) := by
    ext i; fin_cases i
    · exact zmod2_eq_ite_beq (u 0)
    · exact zmod2_eq_ite_beq (u 1)
  rw [heq]; refine h (u 0 == 1) (u 1 == 1) ?_
  by_contra hfalse; simp only [Bool.not_eq_true, Bool.or_eq_false_iff,
    zmod2_beq_one_eq_false_iff] at hfalse
  exact hu (by ext i; fin_cases i <;> simp [hfalse.1, hfalse.2])

private lemma forall_fin3_ne_zero_zmod2 {P : (Fin 3 → ZMod 2) → Prop}
    (h : ∀ b₀ b₁ b₂ : Bool, (b₀ || b₁ || b₂) = true →
      P (fun i ↦ match i.1 with
        | 0 => if b₀ then 1 else 0
        | 1 => if b₁ then 1 else 0
        | _ => if b₂ then 1 else 0)) :
    ∀ u : Fin 3 → ZMod 2, u ≠ 0 → P u := by
  intro u hu
  have heq : u = fun i ↦ match i.1 with
      | 0 => if u 0 == 1 then 1 else 0
      | 1 => if u 1 == 1 then 1 else 0
      | _ => if u 2 == 1 then 1 else 0 := by
    ext i; fin_cases i
    · exact zmod2_eq_ite_beq (u 0)
    · exact zmod2_eq_ite_beq (u 1)
    · exact zmod2_eq_ite_beq (u 2)
  rw [heq]; refine h (u 0 == 1) (u 1 == 1) (u 2 == 1) ?_
  by_contra hfalse; simp only [Bool.not_eq_true, Bool.or_eq_false_iff,
    zmod2_beq_one_eq_false_iff] at hfalse
  exact hu (by ext i; fin_cases i <;> simp [hfalse.1.1, hfalse.1.2, hfalse.2])

/-- Concrete intended-domain witness for Type-I GRCs: an explicit regular, non-degenerate
$[(3, 2), 2, 3]_2$ Type-I GRC attaining SBDH optimality. -/
theorem exists_nondegenerate_typeIGRC_witness :
    ∃ (k m n : ℕ) (G : Matrix (Fin k) (Fin n) (ZMod 2))
      (A : Fin m → Matrix (Fin n) (Fin n) (ZMod 2)),
      2 ≤ k ∧ 2 ≤ m ∧ IsTypeIGRC A ∧ IsRegularTypeIGRC A ∧ IsNonDegenerateTypeIGRC A ∧
        Module.finrank (ZMod 2) (typeIGRCCode G A) = k ∧
        blockMinDist m n (typeIGRCCode G A : Set (Fin (m * n) → ZMod 2)) = 3 ∧
        IsSBDHOptimalTypeI (typeIGRCCode G A) := by
  let G : Matrix (Fin 2) (Fin 3) (ZMod 2) :=
    Matrix.of fun i j ↦ if i.1 = j.1 ∨ j.1 = 2 then 1 else 0
  let σ : Equiv.Perm (Fin 3) := TauCeti.cyclicShiftPerm 3
  let A : Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 2) := fun r ↦ ((σ ^ r.1)⁻¹).permMatrix (ZMod 2)
  let A₀ : Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 2) :=
    fun r ↦ if r.1 = 0 then 1 else σ⁻¹.permMatrix (ZMod 2)
  have hAA₀ : A = A₀ := by ext r i j; fin_cases r <;> simp [A, A₀, Matrix.one_apply]
  have hreg : IsRegularTypeIGRC A := isRegularTypeIGRC_permMatrix σ 2
  have htype : IsTypeIGRC A := ((isRegularTypeIGRC_def A).mp hreg).1
  have hnd : IsNonDegenerateTypeIGRC A := by
    rw [isNonDegenerateTypeIGRC_def, hAA₀, Fintype.linearIndependent_iff]
    intro g hg
    have ha00 : A₀ 0 0 0 = 1 ∧ A₀ 1 0 0 = 0 := by decide
    have ha_other : (A₀ 0 0 1 = 0 ∧ A₀ 1 0 1 = 1) ∨ (A₀ 0 0 2 = 0 ∧ A₀ 1 0 2 = 1) := by decide
    have h00 : g 0 = 0 := by
      have h := congrFun (congrFun hg 0) 0
      rw [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        ha00.1, ha00.2] at h
      simpa using h
    have h01 : g 1 = 0 := by
      rcases ha_other with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · have h := congrFun (congrFun hg 0) 1
        rw [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, h0, h1] at h
        simpa using h
      · have h := congrFun (congrFun hg 0) 2
        rw [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, h0, h1] at h
        simpa using h
    intro i; fin_cases i
    · exact h00
    · exact h01
  have hG_li : LinearIndependent (ZMod 2) G.row :=
    linearIndependent_row_of_left_id (by decide) G (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> decide)
  have hdim : Module.finrank (ZMod 2) (typeIGRCCode G A) = 2 :=
    finrank_typeIGRCCode (by decide : 0 < 2) hG_li htype
  have hC : typeIGRCCode G A ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hdist : blockMinDist 2 3 (typeIGRCCode G A : Set (Fin (2 * 3) → ZMod 2)) = 3 := by
    rw [typeIGRCCode_def, hAA₀]
    have hC₀ : (typeIGRCGenMatrix G A₀).generatedBy ≠ ⊥ := by rwa [← hAA₀, ← typeIGRCCode_def]
    exact blockMinDist_generatedBy_eq (typeIGRCGenMatrix G A₀) 3 hC₀
      (fun h ↦ absurd (congrFun h 0) (by decide)) (by decide)
      (forall_fin2_ne_zero_zmod2 fun b₀ b₁ hb ↦ by
        cases b₀ <;> cases b₁ <;> first | contradiction | decide)
  have hG_min : (G.generatedBy : Set (Fin 3 → ZMod 2)).hammingMinDist = 2 :=
    hammingMinDist_generatedBy_eq G 2 (fun h ↦ absurd (congrFun h 0) (by decide)) (by decide)
      (forall_fin2_ne_zero_zmod2 fun b₀ b₁ hb ↦ by
        cases b₀ <;> cases b₁ <;> first | contradiction | decide)
  refine ⟨2, 2, 3, G, A, le_refl 2, le_refl 2, htype, hreg, hnd, hdim, hdist, ?_⟩
  rw [isSBDHOptimalTypeI_def]
  intro r hr1 hr2; rintro ⟨G', A', hA', _, hdim', hdist'⟩
  generalize hk' : Module.finrank (ZMod 2) (typeIGRCCode G A) = k' at G' hdim' hdist'
  rw [hdim] at hk'; subst hk'
  have hne' : typeIGRCCode G' A' ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim'; omega
  have hsing := (blockSingletonBound hr1 hne').1; rw [hdim'] at hsing
  rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
  · rw [subBlockMinDist_one_typeIGRC (by decide : 1 ≤ 2) G htype, hG_min] at hdist'; omega
  · rw [subBlockMinDist_self, hdist] at hdist'; omega

/-- Concrete intended-domain witness for Type-II GRCs: an explicit regular, non-degenerate
$[(4, 2), 3, 3]_2$ Type-II GRC attaining both SBDH optimality and SHDH optimality. -/
theorem exists_nondegenerate_typeIIGRC_witness :
    ∃ (k m n : ℕ) (G : Matrix (Fin k) (Fin n) (ZMod 2))
      (B : Fin m → Matrix (Fin k) (Fin k) (ZMod 2)),
      2 ≤ k ∧ 2 ≤ m ∧ IsTypeIIGRC B ∧ IsRegularTypeIIGRC B ∧ IsNonDegenerateTypeIIGRC B ∧
        Module.finrank (ZMod 2) (typeIIGRCCode G B) = k ∧
        blockMinDist m n (typeIIGRCCode G B : Set (Fin (m * n) → ZMod 2)) = 3 ∧
        IsSBDHOptimalTypeII (typeIIGRCCode G B) ∧ IsSHDHOptimalTypeII (typeIIGRCCode G B) := by
  let G : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
    Matrix.of fun i j ↦ if i.1 = j.1 ∨ j.1 = 3 then 1 else 0
  let B : Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 2) := fun r ↦ witnessB₁ ^ r.1
  let B₀ : Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 2) := fun r ↦ if r.1 = 0 then 1 else witnessB₁
  have hBB₀ : B = B₀ := witnessB_pow_eq
  have hreg : IsRegularTypeIIGRC B := isRegularTypeIIGRC_witnessB
  have htype : IsTypeIIGRC B := ((isRegularTypeIIGRC_def B).mp hreg).1
  have hnd : IsNonDegenerateTypeIIGRC B := isNonDegenerateTypeIIGRC_witnessB
  have hG_li : LinearIndependent (ZMod 2) G.row :=
    linearIndependent_row_of_left_id (by decide) G (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> decide)
  have hdim : Module.finrank (ZMod 2) (typeIIGRCCode G B) = 3 :=
    finrank_typeIIGRCCode (by decide : 0 < 2) hG_li htype
  have hC : typeIIGRCCode G B ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hG_min : (G.generatedBy : Set (Fin 4 → ZMod 2)).hammingMinDist = 2 :=
    hammingMinDist_generatedBy_eq G 2 (fun h ↦ absurd (congrFun h 0) (by decide)) (by decide)
      (forall_fin3_ne_zero_zmod2 fun b₀ b₁ b₂ hb ↦ by
        cases b₀ <;> cases b₁ <;> cases b₂ <;> first | contradiction | decide)
  have hC_ham : (typeIIGRCCode G B : Set (Fin (2 * 4) → ZMod 2)).hammingMinDist = 4 := by
    rw [typeIIGRCCode_def, hBB₀]
    exact hammingMinDist_generatedBy_eq (typeIIGRCGenMatrix G B₀) 4
      (fun h ↦ absurd (congrFun h 0) (by decide)) (by decide)
      (forall_fin3_ne_zero_zmod2 fun b₀ b₁ b₂ hb ↦ by
        cases b₀ <;> cases b₁ <;> cases b₂ <;> first | contradiction | decide)
  have hdist : blockMinDist 2 4 (typeIIGRCCode G B : Set (Fin (2 * 4) → ZMod 2)) = 3 := by
    rw [typeIIGRCCode_def, hBB₀]
    have hC₀ : (typeIIGRCGenMatrix G B₀).generatedBy ≠ ⊥ := by rwa [← hBB₀, ← typeIIGRCCode_def]
    exact blockMinDist_generatedBy_eq (typeIIGRCGenMatrix G B₀) 3 hC₀
      (fun h ↦ absurd (congrFun h 0) (by decide)) (by decide)
      (forall_fin3_ne_zero_zmod2 fun b₀ b₁ b₂ hb ↦ by
        cases b₀ <;> cases b₁ <;> cases b₂ <;> first | contradiction | decide)
  refine ⟨3, 2, 4, G, B, by decide, le_refl 2, htype, hreg, hnd, hdim, hdist, ?_, ?_⟩
  · rw [isSBDHOptimalTypeII_def]
    intro r hr1 hr2; rintro ⟨G', B', _, hB', _, hdim', hdist'⟩
    generalize hk' : Module.finrank (ZMod 2) (typeIIGRCCode G B) = k' at G' B' hB' hdim' hdist'
    rw [hdim] at hk'; subst hk'
    have hne' : typeIIGRCCode G' B' ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim'; omega
    have hsing := (blockSingletonBound hr1 hne').1; rw [hdim'] at hsing
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
    · rw [subBlockMinDist_one_typeIIGRC (by decide : 1 ≤ 2) G htype, hG_min] at hdist'; omega
    · rw [subBlockMinDist_self, hdist] at hdist'; omega
  · rw [isSHDHOptimalTypeII_def]
    intro r hr1 hr2; rintro ⟨G', B', _, hB', _, hdim', hdist'⟩
    generalize hk' : Module.finrank (ZMod 2) (typeIIGRCCode G B) = k' at G' B' hB' hdim' hdist'
    rw [hdim] at hk'; subst hk'
    rcases (by omega : r = 1 ∨ r = 2) with rfl | rfl
    · rw [subHammingMinDist_one_typeIIGRC (by decide : 1 ≤ 2) G htype, hG_min,
        subHammingMinDist_one_typeIIGRC (by decide : 1 ≤ 2) G' hB'] at hdist'
      have hle_fin := finrank_typeIIGRCCode_le G' B'; rw [hdim'] at hle_fin
      have hk2 : 2 ≤ Module.finrank (ZMod 2) G'.generatedBy := by omega
      have hG'_ne : G'.generatedBy ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hk2; omega
      have hg := TauCeti.griesmerBound_le_card (C := G'.generatedBy) hG'_ne
      rw [ZMod.card, Fintype.card_fin] at hg
      have hg2 := (TauCeti.griesmerBound_mono_middle hk2 2 _).trans hg
      have hmono := TauCeti.griesmerBound_mono_right (by omega : 3 ≤
        (G'.generatedBy : Set (Fin 4 → ZMod 2)).hammingMinDist) 2 2
      have hval : TauCeti.griesmerBound 2 2 3 = 5 := by rw [TauCeti.griesmerBound_def]; decide
      omega
    · rw [subHammingMinDist_self, subHammingMinDist_self, hC_ham] at hdist'
      have hne' : typeIIGRCCode G' B' ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim'; omega
      have hg := TauCeti.griesmerBound_le_card (C := typeIIGRCCode G' B') hne'
      rw [hdim', ZMod.card, Fintype.card_fin] at hg
      have hmono := TauCeti.griesmerBound_mono_right (by omega : 5 ≤
        (typeIIGRCCode G' B' : Set (Fin (2 * 4) → ZMod 2)).hammingMinDist) 2 3
      have hval : TauCeti.griesmerBound 2 3 5 = 10 := by rw [TauCeti.griesmerBound_def]; decide
      omega

/-- Concrete intended-domain witness for `OutperformsExtensionField`: an explicit non-degenerate
$[(6, 2), 3, 5]_2$ Type-II GRC outperforming all $\mathbb{F}_4$-linear codes. -/
theorem exists_outperformsExtensionField_typeIIGRC_witness :
    ∃ (k m n : ℕ) (G : Matrix (Fin k) (Fin n) (ZMod 2))
      (B : Fin m → Matrix (Fin k) (Fin k) (ZMod 2)),
      2 ≤ k ∧ 2 ≤ m ∧ IsTypeIIGRC B ∧ IsRegularTypeIIGRC B ∧ IsNonDegenerateTypeIIGRC B ∧
        Module.finrank (ZMod 2) (typeIIGRCCode G B) = k ∧
        blockMinDist m n (typeIIGRCCode G B : Set (Fin (m * n) → ZMod 2)) = 5 ∧
        OutperformsExtensionField (typeIIGRCCode G B) := by
  let G : Matrix (Fin 3) (Fin 6) (ZMod 2) :=
    Matrix.of fun i j ↦
      if i.1 = j.1 then 1
      else match i.1, j.1 with
        | 0, 3 => 1 | 0, 4 => 1
        | 1, 3 => 1 | 1, 5 => 1
        | 2, 4 => 1 | 2, 5 => 1
        | _, _ => 0
  let B : Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 2) := fun r ↦ witnessB₁ ^ r.1
  let B₀ : Fin 2 → Matrix (Fin 3) (Fin 3) (ZMod 2) := fun r ↦ if r.1 = 0 then 1 else witnessB₁
  have hBB₀ : B = B₀ := witnessB_pow_eq
  have hreg : IsRegularTypeIIGRC B := isRegularTypeIIGRC_witnessB
  have htype : IsTypeIIGRC B := ((isRegularTypeIIGRC_def B).mp hreg).1
  have hnd : IsNonDegenerateTypeIIGRC B := isNonDegenerateTypeIIGRC_witnessB
  have hG_li : LinearIndependent (ZMod 2) G.row :=
    linearIndependent_row_of_left_id (by decide) G (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> decide)
  have hdim : Module.finrank (ZMod 2) (typeIIGRCCode G B) = 3 :=
    finrank_typeIIGRCCode (by decide : 0 < 2) hG_li htype
  have hC : typeIIGRCCode G B ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hdim; omega
  have hdist : blockMinDist 2 6 (typeIIGRCCode G B : Set (Fin (2 * 6) → ZMod 2)) = 5 := by
    rw [typeIIGRCCode_def, hBB₀]
    have hC₀ : (typeIIGRCGenMatrix G B₀).generatedBy ≠ ⊥ := by rwa [← hBB₀, ← typeIIGRCCode_def]
    exact blockMinDist_generatedBy_eq (typeIIGRCGenMatrix G B₀) 5 hC₀
      (fun h ↦ absurd (congrFun h 0) (by decide)) (by decide)
      (forall_fin3_ne_zero_zmod2 fun b₀ b₁ b₂ hb ↦ by
        cases b₀ <;> cases b₁ <;> cases b₂ <;> first | contradiction | decide)
  refine ⟨3, 2, 6, G, B, by decide, le_refl 2, htype, hreg, hnd, hdim, hdist, ?_⟩
  rw [outperformsExtensionField_def]
  rintro ⟨D, hD_dim, hD_dist⟩; rw [hdim] at hD_dim
  have hD_dim4 : Module.finrank (ZMod 2) D = 4 := by omega
  have hD_ne : D ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hD_dim4; omega
  have hg := blockGriesmerBound_le_mul_projSum (by decide : 1 ≤ 2) hD_ne
  rw [hD_dim4, hD_dist, hdist, ZMod.card] at hg
  have hval : blockGriesmerBound 2 2 4 5 = 20 ∧ 6 * projSum 2 2 = 18 := by decide
  omega

end ConcreteWitnesses

end Papers.arxiv_2511_15207
