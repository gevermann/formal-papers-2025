module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikael de la Salle, "Random walk on
   hyperbolic groups and proper powers", arXiv:2508.05438v1, https://arxiv.org/abs/2508.05438v1.
   Original paper copyright (c) 2025 Mikael de la Salle, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05438.EdgeChainGeodesics
public import Papers.arxiv_2508_05438.WalkSplicing
public import TauCeti.Algebra.Group.Conj

/-!
# Minimal Conjugacy-Class Lengths and Quasi-Geodesic Conjugation (Lemma 2.2)

This module defines the minimal Cayley word length $|C| = \min \{ |x|_S \mid x \in C \}$ of a
conjugacy class $C \in \mathrm{ConjClasses}(G)$ and proves Lemma 2.2
(`\label{lem:single_conjugacy_class}`) of de la Salle's paper `arXiv:2508.05438`:

- `Papers.arxiv_2508_05438.conjLength`: minimal Cayley word length $|C|$ of a conjugacy class,
  with basic lemmas (`conjLength_le_cayleyWordLength`,
  `exists_mem_conjClasses_cayleyWordLength_eq`, `conjLength_eq_zero_iff`, `conjLength_inv`).
- `Papers.arxiv_2508_05438.exists_conjPiece_subset_le_card`: Lemma 2.2
  (`\label{lem:single_conjugacy_class}`), producing a finite subset $\mathcal{P}_C \subseteq C$ of
  cardinality at most $|B_S(\lfloor 9\delta \rfloor_+)| \cdot \max(|C|, 1)$ such that every
  $x \in C$ writes as $x = g h g^{-1}$ with $h \in \mathcal{P}_C$ and
  $|g|_S + |h|_S + |g^{-1}|_S \le |x|_S + 14\delta$.

## Source correspondence

- `RW_hyperbolic.tex` (`arXiv:2508.05438`):
  - Conjugacy-class length $|C|$ (`conjLength`)
  - `\label{lem:single_conjugacy_class}` (`exists_conjPiece_subset_le_card`)
-/

public section

namespace Papers.arxiv_2508_05438

open Finset Metric Set TauCeti

section ConjugacyClassLength

variable {G : Type*} [Group G]

/-- Minimal Cayley word length $|C| = \min \{|x|_S \mid x \in C\}$ of a conjugacy class $C$. -/
noncomputable def conjLength (S : Set G) (C : ConjClasses G) : ℕ :=
  sInf ((fun x : G ↦ Group.cayleyWordLength S x) '' C.carrier)

/-- Definition unfolding for `conjLength`. -/
theorem conjLength_def (S : Set G) (C : ConjClasses G) :
    conjLength S C = sInf ((fun x : G ↦ Group.cayleyWordLength S x) '' C.carrier) := by rfl

/-- The minimal conjugacy-class length is bounded above by the word length of any element in $C$. -/
theorem conjLength_le_cayleyWordLength (S : Set G) {C : ConjClasses G} {x : G}
    (hx : x ∈ C.carrier) :
    conjLength S C ≤ Group.cayleyWordLength S x :=
  Nat.sInf_le ⟨x, hx, rfl⟩

/-- Every conjugacy class contains an element realizing `conjLength S C`. -/
theorem exists_mem_conjClasses_cayleyWordLength_eq (S : Set G) (C : ConjClasses G) :
    ∃ h ∈ C.carrier, Group.cayleyWordLength S h = conjLength S C := by
  obtain ⟨x, rfl⟩ := ConjClasses.exists_rep C
  have hx : x ∈ (ConjClasses.mk x).carrier := ConjClasses.mem_carrier_mk
  obtain ⟨h, hh, hlen⟩ := Nat.sInf_mem
    (s := (fun y : G ↦ Group.cayleyWordLength S y) '' (ConjClasses.mk x).carrier)
    ⟨Group.cayleyWordLength S x, x, hx, rfl⟩
  exact ⟨h, hh, hlen⟩

/-- A conjugacy class has minimal length $0$ if and only if it is the trivial class $\{1\}$. -/
theorem conjLength_eq_zero_iff {S : Set G} (hS : Group.IsFiniteSymmGenSet S) (C : ConjClasses G) :
    conjLength S C = 0 ↔ C = 1 := by
  constructor
  · intro h0
    obtain ⟨h, hh, hlen⟩ := exists_mem_conjClasses_cayleyWordLength_eq S C
    rw [h0, hS.cayleyWordLength_eq_zero_iff] at hlen
    subst hlen
    exact (ConjClasses.mem_carrier_iff_mk_eq.mp hh).symm
  · rintro rfl
    have h1 : (1 : G) ∈ (1 : ConjClasses G).carrier := ConjClasses.mem_carrier_mk
    exact le_antisymm ((conjLength_le_cayleyWordLength S h1).trans (by simp)) (Nat.zero_le _)

/-- Minimal conjugacy-class length is invariant under inversion. -/
theorem conjLength_inv {S : Set G} (hS : Group.IsFiniteSymmGenSet S) (C : ConjClasses G) :
    conjLength S C⁻¹ = conjLength S C := by
  have heq : ((fun x : G ↦ Group.cayleyWordLength S x) '' (C⁻¹).carrier) =
      ((fun x : G ↦ Group.cayleyWordLength S x) '' C.carrier) := by
    ext n
    simp only [Set.mem_image, ConjClasses.mem_carrier_inv_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x⁻¹, hx, hS.cayleyWordLength_inv x⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x⁻¹, by rwa [inv_inv], hS.cayleyWordLength_inv x⟩
  rw [conjLength_def, conjLength_def, heq]

/-- Word length of a product of $m$ generators from $S$ is at most $m$. -/
theorem cayleyWordLength_finWordProd_le {S : Set G} (hS : Group.IsFiniteSymmGenSet S) {m : ℕ}
    (w : Fin m → S) :
    Group.cayleyWordLength S (finWordProd (fun i ↦ (w i).1)) ≤ m := by
  rw [hS.cayleyWordLength_le_iff, Group.cayleyBall_def]
  exact Monoid.mem_pow_iff_exists_isWordOver.mpr
    ⟨List.ofFn (fun i ↦ (w i).1),
      Monoid.isWordOver_iff.mpr ⟨fun z hz ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
        exact (w i).2, rfl⟩,
      by simp⟩

private lemma isGeodesicSegment_reverse {X : Type*} [PseudoMetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSegment γ x y) :
    IsGeodesicSegment (fun s ↦ γ (1 - s)) y x where
  source := by simpa using hγ.target
  target := by simpa using hγ.source
  dist_eq u hu v hv := by
    have hu' : 1 - u ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hv' : 1 - v ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    rw [hγ.dist_eq _ hu' _ hv', dist_comm x y,
      show (1 - u) - (1 - v) = -(u - v) by ring, abs_neg]

/-- **Lemma 2.2 (`\label{lem:single_conjugacy_class}`)**: for every conjugacy class $C$, there is a
finite subset $\mathcal{P}_C \subseteq C$ of size $O(|C|)$ (bounded by
$|B_S(\lfloor 9\delta \rfloor_+)| \cdot \max(|C|, 1)$) such that every $x \in C$ writes as
$x = g h g^{-1}$ with $h \in \mathcal{P}_C$ and
$|g|_S + |h|_S + |g^{-1}|_S \le |x|_S + 14\delta$. -/
theorem exists_conjPiece_subset_le_card {S : Set G} (hS : Group.IsFiniteSymmGenSet S)
    [Fact (SimpleGraph.mulCayley S).Connected]
    {δ : ℝ} (hδ : IsHyperbolicConst (SimpleGraph.mulCayley S).toUnitMetricGraph.Point δ)
    (hδ2 : 2 ≤ δ) (C : ConjClasses G) :
    ∃ P : Finset G,
      (P : Set G) ⊆ C.carrier ∧
      P.card ≤ (Group.cayleyBall S ⌊9 * δ⌋₊).ncard * max (conjLength S C) 1 ∧
      ∀ x ∈ C.carrier, ∃ (g : G) (h : G), h ∈ P ∧ x = g * h * g⁻¹ ∧
        (Group.cayleyWordLength S g : ℝ) + (Group.cayleyWordLength S h : ℝ) +
          (Group.cayleyWordLength S g⁻¹ : ℝ) ≤
        (Group.cayleyWordLength S x : ℝ) + 14 * δ := by
  classical
  let X := (SimpleGraph.mulCayley S).toUnitMetricGraph.Point
  let R₉ : ℕ := ⌊9 * δ⌋₊
  have hB₉_fin : (Group.cayleyBall S R₉).Finite := Group.finite_cayleyBall hS.finite R₉
  have hA_pos : 1 ≤ (Group.cayleyBall S R₉).ncard :=
    Group.one_le_cayleyGrowth hS.finite hS.one_mem R₉
  set k : ℕ := conjLength S C
  by_cases hk0 : k = 0
  · have hC1 : C = 1 := (conjLength_eq_zero_iff hS C).mp hk0
    subst hC1
    have h1_mem : (1 : G) ∈ (1 : ConjClasses G).carrier := ConjClasses.mem_carrier_mk
    refine ⟨{1}, by simpa using h1_mem, ?_, fun x hx ↦ ?_⟩
    · simp only [Finset.card_singleton]
      exact hA_pos.trans (Nat.le_mul_of_pos_right _ (by omega))
    · have hx1 : x = 1 := by
        rw [ConjClasses.mem_carrier_iff_mk_eq] at hx
        change ConjClasses.mk x = ConjClasses.mk (1 : G) at hx
        rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hx
        obtain ⟨c, hc⟩ := hx
        calc x = c⁻¹ * (c * x * c⁻¹) * c := by group
          _ = c⁻¹ * 1 * c := by rw [hc]
          _ = 1 := by group
      subst hx1
      refine ⟨1, 1, Finset.mem_singleton_self 1, by simp, ?_⟩
      simp; linarith
  · have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hex_P : ∃ P : Finset G,
        P.Nonempty ∧
        (P : Set G) ⊆ C.carrier ∧
        P.card ≤ (Group.cayleyBall S R₉).ncard * max k 1 ∧
        ((k : ℝ) ≤ 9 * δ → ∀ y ∈ C.carrier, Group.cayleyWordLength S y ≤ R₉ → y ∈ P) ∧
        ∀ h ∈ P, ∃ (l : Fin (Group.cayleyWordLength S h) → S),
          finWordProd (fun i ↦ (l i).1) = h ∧
          ∀ i : Fin (Group.cayleyWordLength S h + 1),
            let u := finWordProd (fun j : Fin i.1 ↦ (l ⟨j.1, by omega⟩).1)
            u⁻¹ * h * u ∈ P := by
      by_cases hk_le : (k : ℝ) ≤ 9 * δ
      · let P : Finset G :=
          hB₉_fin.toFinset.filter fun h ↦ h ∈ C.carrier ∧ Group.cayleyWordLength S h ≤ R₉
        have hP_ne : P.Nonempty := by
          obtain ⟨h₀, hh₀_mem, hh₀_len⟩ := exists_mem_conjClasses_cayleyWordLength_eq S C
          have hlen_R : Group.cayleyWordLength S h₀ ≤ R₉ := by
            rw [hh₀_len]; exact Nat.le_floor hk_le
          refine ⟨h₀, Finset.mem_filter.mpr
            ⟨hB₉_fin.mem_toFinset.mpr (hS.cayleyWordLength_le_iff.mp hlen_R), hh₀_mem, hlen_R⟩⟩
        have hP_sub : (P : Set G) ⊆ C.carrier := fun h hh ↦
          (Finset.mem_filter.mp (Finset.mem_coe.mp hh)).2.1
        have hP_card : P.card ≤ (Group.cayleyBall S R₉).ncard * max k 1 := by
          have h1 : P.card ≤ (Group.cayleyBall S R₉).ncard := by
            calc P.card ≤ hB₉_fin.toFinset.card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = (hB₉_fin.toFinset : Set G).ncard := (Set.ncard_coe_finset _).symm
              _ = (Group.cayleyBall S R₉).ncard := by rw [hB₉_fin.coe_toFinset]
          exact h1.trans (Nat.le_mul_of_pos_right _ (by omega))
        have hP_all : (k : ℝ) ≤ 9 * δ →
            ∀ y ∈ C.carrier, Group.cayleyWordLength S y ≤ R₉ → y ∈ P := fun _ y hy hlen ↦
          Finset.mem_filter.mpr
            ⟨hB₉_fin.mem_toFinset.mpr (hS.cayleyWordLength_le_iff.mp hlen), hy, hlen⟩
        refine ⟨P, hP_ne, hP_sub, hP_card, hP_all, fun h hh ↦ ?_⟩
        obtain ⟨l, hl⟩ := exists_finWord_of_cayleyWordLength_le hS
          (le_rfl : Group.cayleyWordLength S h ≤ Group.cayleyWordLength S h)
        refine ⟨l, hl, fun i ↦ ?_⟩
        dsimp only
        set u := finWordProd (fun j : Fin i.1 ↦ (l ⟨j.1, by omega⟩).1)
        set v := finWordProd (fun j : Fin (Group.cayleyWordLength S h - i.1) ↦
          (l ⟨i.1 + j.1, by omega⟩).1)
        have huv : u * v = h := by
          rw [← hl]; exact finWordProd_prefix_mul_suffix (Nat.lt_succ_iff.mp i.2) (fun j ↦ (l j).1)
        have hconj_eq : u⁻¹ * h * u = v * u := by rw [← huv]; group
        have hlen_u : Group.cayleyWordLength S u ≤ i.1 :=
          cayleyWordLength_finWordProd_le hS (fun j : Fin i.1 ↦ l ⟨j.1, by omega⟩)
        have hlen_v : Group.cayleyWordLength S v ≤ Group.cayleyWordLength S h - i.1 :=
          cayleyWordLength_finWordProd_le hS
            (fun j : Fin (Group.cayleyWordLength S h - i.1) ↦ l ⟨i.1 + j.1, by omega⟩)
        have hlen_vu : Group.cayleyWordLength S (u⁻¹ * h * u) ≤ Group.cayleyWordLength S h := by
          rw [hconj_eq]
          exact (hS.cayleyWordLength_mul_le v u).trans (by omega)
        have hh_mem := Finset.mem_filter.mp hh
        have hlen_le_R : Group.cayleyWordLength S (u⁻¹ * h * u) ≤ R₉ :=
          hlen_vu.trans hh_mem.2.2
        refine hP_all hk_le _ ?_ hlen_le_R
        rw [ConjClasses.mem_carrier_iff_mk_eq] at hh_mem ⊢
        rw [← hh_mem.2.1, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
        exact ⟨u, by group⟩
      · obtain ⟨h₀, hh₀_mem, hh₀_len⟩ := exists_mem_conjClasses_cayleyWordLength_eq S C
        obtain ⟨l₀, hl₀⟩ := exists_finWord_of_cayleyWordLength_le hS hh₀_len.le
        let cyc : Fin k → G := fun r ↦
          let u := finWordProd (fun j : Fin r.1 ↦ (l₀ ⟨j.1, by omega⟩).1)
          u⁻¹ * h₀ * u
        let P : Finset G := Finset.univ.image cyc
        have hP_ne : P.Nonempty := ⟨cyc ⟨0, hk_pos⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
        have hP_sub : (P : Set G) ⊆ C.carrier := by
          intro h hh
          obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hh)
          rw [ConjClasses.mem_carrier_iff_mk_eq] at hh₀_mem ⊢
          rw [← hh₀_mem, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
          exact ⟨finWordProd (fun j : Fin r.1 ↦ (l₀ ⟨j.1, by omega⟩).1),
            by dsimp only [cyc]; group⟩
        have hP_card : P.card ≤ (Group.cayleyBall S R₉).ncard * max k 1 := by
          have h1 : P.card ≤ k := (Finset.card_image_le).trans (by simp)
          exact h1.trans ((Nat.le_mul_of_pos_left _ hA_pos).trans
            (Nat.mul_le_mul_left _ (le_max_left k 1)))
        have hcyc_len : ∀ r : Fin k, Group.cayleyWordLength S (cyc r) = k := by
          intro r
          have hge : k ≤ Group.cayleyWordLength S (cyc r) :=
            conjLength_le_cayleyWordLength S (hP_sub (Finset.mem_coe.mpr
              (Finset.mem_image_of_mem _ (Finset.mem_univ r))))
          set u := finWordProd (fun j : Fin r.1 ↦ (l₀ ⟨j.1, by omega⟩).1)
          set v := finWordProd (fun j : Fin (k - r.1) ↦ (l₀ ⟨r.1 + j.1, by omega⟩).1)
          have huv : u * v = h₀ := by
            rw [← hl₀]; exact finWordProd_prefix_mul_suffix r.2.le (fun j ↦ (l₀ j).1)
          have hconj_eq : cyc r = v * u := by
            dsimp only [cyc]
            calc u⁻¹ * h₀ * u = u⁻¹ * (u * v) * u := by rw [← huv]
              _ = v * u := by group
          have hlen_u : Group.cayleyWordLength S u ≤ r.1 :=
            cayleyWordLength_finWordProd_le hS (fun j : Fin r.1 ↦ l₀ ⟨j.1, by omega⟩)
          have hlen_v : Group.cayleyWordLength S v ≤ k - r.1 :=
            cayleyWordLength_finWordProd_le hS (fun j : Fin (k - r.1) ↦ l₀ ⟨r.1 + j.1, by omega⟩)
          have hle : Group.cayleyWordLength S (cyc r) ≤ k := by
            rw [hconj_eq]; exact (hS.cayleyWordLength_mul_le v u).trans (by omega)
          omega
        refine ⟨P, hP_ne, hP_sub, hP_card, fun h_abs ↦ absurd h_abs hk_le, fun h hh ↦ ?_⟩
        obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hh
        have hlen_r : Group.cayleyWordLength S (cyc r) = k := hcyc_len r
        let l : Fin (Group.cayleyWordLength S (cyc r)) → S := fun j ↦
          l₀ ⟨(r.1 + j.1) % k, Nat.mod_lt _ hk_pos⟩
        have hl_prod : finWordProd (fun j ↦ (l j).1) = cyc r := by
          set u := finWordProd (fun j : Fin r.1 ↦ (l₀ ⟨j.1, by omega⟩).1)
          set v := finWordProd (fun j : Fin (k - r.1) ↦ (l₀ ⟨r.1 + j.1, by omega⟩).1)
          have huv : u * v = h₀ := by
            rw [← hl₀]; exact finWordProd_prefix_mul_suffix r.2.le (fun j ↦ (l₀ j).1)
          have hconj_eq : cyc r = v * u := by
            dsimp only [cyc]
            calc u⁻¹ * h₀ * u = u⁻¹ * (u * v) * u := by rw [← huv]
              _ = v * u := by group
          have hlist : List.ofFn (fun j : Fin (Group.cayleyWordLength S (cyc r)) ↦ (l j).1) =
              List.ofFn (fun j : Fin (k - r.1) ↦ (l₀ ⟨r.1 + j.1, by omega⟩).1) ++
                List.ofFn (fun j : Fin r.1 ↦ (l₀ ⟨j.1, by omega⟩).1) := by
            refine List.ext_getElem (by simp [hlen_r]) fun j hj1 hj2 ↦ ?_
            simp only [List.length_ofFn, hlen_r] at hj1
            simp only [List.getElem_ofFn, l]
            by_cases hj : j < k - r.1
            · rw [List.getElem_append_left (by simp [hj])]
              simp only [List.getElem_ofFn, Nat.mod_eq_of_lt (by omega : r.1 + j < k)]
            · have hge : k - r.1 ≤ j := by omega
              rw [List.getElem_append_right (by simp; omega)]
              simp only [List.getElem_ofFn, List.length_ofFn]
              congr 2; apply Fin.ext; dsimp only
              have heq : r.1 + j = k + (j - (k - r.1)) := by omega
              rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          calc finWordProd (fun j ↦ (l j).1)
              = (List.ofFn (fun j ↦ (l j).1)).prod := rfl
            _ = v * u := by rw [hlist, List.prod_append]; rfl
            _ = cyc r := hconj_eq.symm
        refine ⟨l, hl_prod, fun i ↦ ?_⟩
        dsimp only
        set u_i := finWordProd (fun j : Fin i.1 ↦ (l ⟨j.1, by omega⟩).1)
        set u_r := finWordProd (fun j : Fin r.1 ↦ (l₀ ⟨j.1, by omega⟩).1)
        have hrel : u_r * u_i =
            (if r.1 + i.1 < k then 1 else h₀) *
              finWordProd (fun j : Fin ((r.1 + i.1) % k) ↦
                (l₀ ⟨j.1, lt_trans j.2 (Nat.mod_lt _ hk_pos)⟩).1) := by
          by_cases hlt : r.1 + i.1 < k
          · simp only [hlt, ↓reduceIte, one_mul]
            have hmod_lt : (r.1 + i.1) % k = r.1 + i.1 := Nat.mod_eq_of_lt hlt
            have hlist : List.ofFn (fun j : Fin r.1 ↦ (l₀ ⟨j.1, by omega⟩).1) ++
                List.ofFn (fun j : Fin i.1 ↦ (l ⟨j.1, by omega⟩).1) =
                List.ofFn (fun j : Fin ((r.1 + i.1) % k) ↦
                  (l₀ ⟨j.1, lt_trans j.2 (Nat.mod_lt _ hk_pos)⟩).1) := by
              refine List.ext_getElem (by simp [hmod_lt]) fun j hj1 hj2 ↦ ?_
              simp only [List.length_ofFn] at hj2
              by_cases hj : j < r.1
              · simp [hj, List.getElem_append_left]
              · have hge : r.1 ≤ j := by omega
                rw [List.getElem_append_right (by simpa using hge)]
                simp only [List.getElem_ofFn, List.length_ofFn, l]
                congr 2; apply Fin.ext; dsimp only
                rw [Nat.add_sub_of_le hge, Nat.mod_eq_of_lt (by omega)]
            dsimp only [u_r, u_i]
            rw [finWordProd_def, finWordProd_def, finWordProd_def, ← List.prod_append, hlist]
          · have hge : k ≤ r.1 + i.1 := by omega
            simp only [hlt, ↓reduceIte]
            have hmod_eq : (r.1 + i.1) % k = r.1 + i.1 - k := by
              have h1 : r.1 + i.1 = k + (r.1 + i.1 - k) := by omega
              have h2 : r.1 + i.1 - k < k := by omega
              conv_lhs => rw [h1]
              rw [Nat.add_mod_left, Nat.mod_eq_of_lt h2]
            have hlist : List.ofFn (fun j : Fin r.1 ↦ (l₀ ⟨j.1, by omega⟩).1) ++
                List.ofFn (fun j : Fin i.1 ↦ (l ⟨j.1, by omega⟩).1) =
                List.ofFn (fun j : Fin k ↦ (l₀ j).1) ++
                  List.ofFn (fun j : Fin ((r.1 + i.1) % k) ↦
                    (l₀ ⟨j.1, lt_trans j.2 (Nat.mod_lt _ hk_pos)⟩).1) := by
              refine List.ext_getElem (by simp; omega) fun j hj1 hj2 ↦ ?_
              simp only [List.length_append, List.length_ofFn] at hj2
              by_cases hj : j < r.1
              · rw [List.getElem_append_left (by simp [hj]),
                  List.getElem_append_left (by simp; omega)]
                simp
              · have hge_r : r.1 ≤ j := by omega
                rw [List.getElem_append_right (by simp [hge_r])]
                by_cases hjk : j < k
                · rw [List.getElem_append_left (by simp [hjk])]
                  simp only [List.getElem_ofFn, List.length_ofFn, l]
                  congr 2; apply Fin.ext; dsimp only
                  rw [Nat.add_sub_of_le hge_r, Nat.mod_eq_of_lt hjk]
                · have hge_k : k ≤ j := by omega
                  rw [List.getElem_append_right (by simp [hge_k])]
                  simp only [List.getElem_ofFn, List.length_ofFn, l]
                  congr 2; apply Fin.ext; dsimp only
                  have h1 : r.1 + (j - r.1) = k + (j - k) := by omega
                  have h2 : j - k < k := by omega
                  rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
            dsimp only [u_r, u_i]
            rw [finWordProd_def, finWordProd_def, finWordProd_def, ← List.prod_append, hlist,
              List.prod_append, ← finWordProd_def]
            exact congrArg (· * _) hl₀
        have hconj_cyc : u_i⁻¹ * cyc r * u_i =
            cyc ⟨(r.1 + i.1) % k, Nat.mod_lt _ hk_pos⟩ := by
          dsimp only [cyc]
          have hcomm_h0 : (if r.1 + i.1 < k then (1 : G) else h₀)⁻¹ * h₀ *
              (if r.1 + i.1 < k then (1 : G) else h₀) = h₀ := by
            split_ifs <;> group
          set u_m := finWordProd (fun j : Fin ((r.1 + i.1) % k) ↦
            (l₀ ⟨j.1, lt_trans j.2 (Nat.mod_lt _ hk_pos)⟩).1)
          calc u_i⁻¹ * (u_r⁻¹ * h₀ * u_r) * u_i
              = (u_r * u_i)⁻¹ * h₀ * (u_r * u_i) := by group
            _ = u_m⁻¹ * ((if r.1 + i.1 < k then (1 : G) else h₀)⁻¹ * h₀ *
                  (if r.1 + i.1 < k then (1 : G) else h₀)) * u_m := by
                rw [hrel]; group
            _ = u_m⁻¹ * h₀ * u_m := by rw [hcomm_h0]
        rw [hconj_cyc]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨P, hP_ne, hP_sub, hP_card, hP_all, hP_cyc⟩ := hex_P
    refine ⟨P, hP_sub, hP_card, fun x hx ↦ ?_⟩
    let L_set : Set ℕ :=
      {m : ℕ | ∃ (g : G) (h : G), h ∈ P ∧ x = g * h * g⁻¹ ∧ Group.cayleyWordLength S g = m}
    have hL_ne : L_set.Nonempty := by
      obtain ⟨h₀, hh₀⟩ := hP_ne
      have hsame : ConjClasses.mk h₀ = ConjClasses.mk x :=
        (ConjClasses.mem_carrier_iff_mk_eq.mp (hP_sub (Finset.mem_coe.mpr hh₀))).trans
          (ConjClasses.mem_carrier_iff_mk_eq.mp hx).symm
      obtain ⟨g, hgx⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hsame)
      exact ⟨Group.cayleyWordLength S g, g, h₀, hh₀, hgx.symm, rfl⟩
    obtain ⟨g, h, hh_mem, hxhg, hg_min⟩ := Nat.sInf_mem hL_ne
    have hg_le : ∀ (g' : G) (h' : G), h' ∈ P → x = g' * h' * g'⁻¹ →
        Group.cayleyWordLength S g ≤ Group.cayleyWordLength S g' := fun g' h' hh' hx' ↦ by
      rw [hg_min]
      exact Nat.sInf_le ⟨g', h', hh', hx', rfl⟩
    refine ⟨g, h, hh_mem, hxhg, ?_⟩
    by_cases hg0 : Group.cayleyWordLength S g = 0
    · have hg1 : g = 1 := (hS.cayleyWordLength_eq_zero_iff g).mp hg0
      subst hg1
      simp only [inv_one, mul_one, one_mul] at hxhg ⊢
      subst hxhg
      simp; linarith
    · have hg_pos : 1 ≤ Group.cayleyWordLength S g := Nat.pos_of_ne_zero hg0
      have hh_len_ge : 8 * δ ≤ (Group.cayleyWordLength S h : ℝ) := by
        by_cases hk_gt : (k : ℝ) ≤ 9 * δ
        · by_contra hlt
          push Not at hlt
          set mg := Group.cayleyWordLength S g
          obtain ⟨m', hm'⟩ : ∃ m' : ℕ, mg = m' + 1 := ⟨mg - 1, by omega⟩
          obtain ⟨lg, hlg⟩ := exists_finWord_of_cayleyWordLength_le hS
            (by omega : Group.cayleyWordLength S g ≤ m' + 1)
          let g' := finWordProd (fun j : Fin m' ↦ (lg j.castSucc).1)
          let s := lg (Fin.last m')
          have hg_split : g = g' * s.1 := by
            rw [← hlg]
            exact finWordProd_succ (fun j ↦ (lg j).1)
          have hlen_g' : Group.cayleyWordLength S g' ≤ m' :=
            cayleyWordLength_finWordProd_le hS (fun j : Fin m' ↦ lg j.castSucc)
          have hlen_s : Group.cayleyWordLength S s.1 ≤ 1 := by
            have hmem1 : s.1 ∈ Group.cayleyBall S 1 := by rw [Group.cayleyBall_one]; exact s.2
            exact Group.cayleyWordLength_le_of_mem hmem1
          have hlen_shs : Group.cayleyWordLength S (s.1 * h * s.1⁻¹) ≤ R₉ := by
            have h1 : Group.cayleyWordLength S (s.1 * h * s.1⁻¹) ≤
                Group.cayleyWordLength S s.1 + Group.cayleyWordLength S h +
                  Group.cayleyWordLength S s.1⁻¹ :=
              (hS.cayleyWordLength_mul_le _ _).trans
                (Nat.add_le_add_right (hS.cayleyWordLength_mul_le _ _) _)
            rw [hS.cayleyWordLength_inv] at h1
            refine Nat.le_floor ?_
            have h1r : (Group.cayleyWordLength S (s.1 * h * s.1⁻¹) : ℝ) ≤
                (Group.cayleyWordLength S h : ℝ) + 2 := by
              have : Group.cayleyWordLength S (s.1 * h * s.1⁻¹) ≤
                  Group.cayleyWordLength S h + 2 := by omega
              exact_mod_cast this
            linarith
          have hshs_mem : s.1 * h * s.1⁻¹ ∈ P := by
            refine hP_all hk_gt _ ?_ hlen_shs
            rw [ConjClasses.mem_carrier_iff_mk_eq]
            rw [← ConjClasses.mem_carrier_iff_mk_eq.mp (hP_sub (Finset.mem_coe.mpr hh_mem)),
              ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
            exact ⟨s.1⁻¹, by group⟩
          have hmin := hg_le g' (s.1 * h * s.1⁻¹) hshs_mem (by rw [hxhg, hg_split]; group)
          omega
        · push Not at hk_gt
          have hge_k : (k : ℝ) ≤ (Group.cayleyWordLength S h : ℝ) := by
            exact_mod_cast conjLength_le_cayleyWordLength S (hP_sub (Finset.mem_coe.mpr hh_mem))
          linarith
      obtain ⟨lh, hlh_prod, hlh_cyc⟩ := hP_cyc h hh_mem
      have hh_pos : 1 ≤ Group.cayleyWordLength S h := by
        have : (0 : ℝ) < (Group.cayleyWordLength S h : ℝ) := by linarith
        exact Nat.cast_pos.mp this
      obtain ⟨γgh, hγgh, hnear⟩ := exists_word_geodesicSegment hS g hh_pos lh (by rw [hlh_prod])
      rw [hlh_prod] at hγgh
      have hgp1 : gromovProduct (.vertex g : X) (.vertex 1) (.vertex (g * h)) ≤ 3 * δ := by
        by_contra hgt
        push Not at hgt
        obtain ⟨s, hs, hds⟩ := exists_point_on_geodesic_dist_source_le_of_gromovProduct_gt
          hδ (by linarith) hgt hγgh
        obtain ⟨i, hi_near⟩ := hnear s hs
        set u := finWordProd (fun j : Fin i.1 ↦ (lh ⟨j.1, by omega⟩).1)
        have hlen_gu : (Group.cayleyWordLength S (g * u) : ℝ) <
            (Group.cayleyWordLength S g : ℝ) := by
          have htri := dist_triangle (.vertex (1 : G) : X) (γgh s) (.vertex (g * u))
          simp only [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
            hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_one_left] at htri hds
          linarith [dist_comm (.vertex (g * u) : X) (γgh s)]
        have hgu_nat : Group.cayleyWordLength S (g * u) < Group.cayleyWordLength S g :=
          Nat.cast_lt.mp hlen_gu
        have hmin := hg_le (g * u) (u⁻¹ * h * u) (hlh_cyc i) (by rw [hxhg]; group)
        omega
      have hgp2 : gromovProduct (.vertex (g * h) : X) (.vertex x) (.vertex g) ≤ 3 * δ := by
        by_contra hgt
        push Not at hgt
        have hγrev := isGeodesicSegment_reverse hγgh
        obtain ⟨s, hs, hds⟩ := exists_point_on_geodesic_dist_source_le_of_gromovProduct_gt
          hδ (by linarith) hgt hγrev
        have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        obtain ⟨i, hi_near⟩ := hnear (1 - s) hs'
        set u := finWordProd (fun j : Fin i.1 ↦ (lh ⟨j.1, by omega⟩).1)
        set v := finWordProd (fun j : Fin (Group.cayleyWordLength S h - i.1) ↦
          (lh ⟨i.1 + j.1, by omega⟩).1)
        have huv : u * v = h := by
          rw [← hlh_prod]
          exact finWordProd_prefix_mul_suffix (Nat.lt_succ_iff.mp i.2) (fun j ↦ (lh j).1)
        let g'' : G := g * v⁻¹
        let h'' : G := u⁻¹ * h * u
        have hx_eq : x = g'' * h'' * g''⁻¹ := by
          have hh'' : h'' = v * u := by dsimp only [h'']; rw [← huv]; group
          dsimp only [g'']
          rw [hh'', hxhg, ← huv]
          group
        have hdist_x_gu : dist (.vertex x : X) (.vertex (g * u)) =
            (Group.cayleyWordLength S g'' : ℝ) := by
          rw [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
            hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_def]
          congr 2
          rw [hxhg, ← huv]
          dsimp only [g'']
          group
        have hdist_x_gh : dist (.vertex x : X) (.vertex (g * h)) =
            (Group.cayleyWordLength S g : ℝ) := by
          rw [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
            hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_def,
            show x⁻¹ * (g * h) = g by rw [hxhg]; group]
        have hlen_g'' : (Group.cayleyWordLength S g'' : ℝ) <
            (Group.cayleyWordLength S g : ℝ) := by
          have htri := dist_triangle (.vertex x : X) (γgh (1 - s)) (.vertex (g * u))
          rw [hdist_x_gu] at htri
          rw [hdist_x_gh] at hds
          linarith
        have hg''_nat : Group.cayleyWordLength S g'' < Group.cayleyWordLength S g :=
          Nat.cast_lt.mp hlen_g''
        have hmin := hg_le g'' h'' (hlh_cyc i) hx_eq
        omega
      have hlem12 := dist_add_dist_add_dist_le_of_gromovProduct hδ.gromovProduct_le
        (x := (.vertex (1 : G) : X)) (y := .vertex g) (z := .vertex (g * h)) (w := .vertex x)
        (α := 3 * δ) hgp1
        (by rw [gromovProduct_comm]; exact hgp2)
        (by
          simp only [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
            hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_def, inv_mul_cancel_left]
          linarith)
      simp only [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex,
        hS.dist_mulCayley_eq_cayleyWordDist, Group.cayleyWordDist_def, inv_one, one_mul,
        inv_mul_cancel_left] at hlem12
      have hx_last : Group.cayleyWordLength S ((g * h)⁻¹ * x) = Group.cayleyWordLength S g⁻¹ := by
        rw [hxhg]; congr 1; group
      rw [hx_last] at hlem12
      linarith

end ConjugacyClassLength

end Papers.arxiv_2508_05438
