module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Sardón, X. Zhao, "(Quasi) Hamiltonian
   Systems and Non-Decomposable Poisson Geometry", arXiv:2510.08307 (v1),
   https://arxiv.org/abs/2510.08307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08307.SchoutenBracketHalf

/-!
# The Schouten–Nijenhuis Bracket on Smooth Multivector Fields

Formalization of the Schouten–Nijenhuis bracket `[·, ·]_S : 𝔛^k(M) × 𝔛^l(M) → 𝔛^{k+l-1}(M)` and
its structural identities from Section 2 of C. Sardón and X. Zhao, *(Quasi) Hamiltonian Systems and
Non-Decomposable Poisson Geometry* (`arXiv:2510.08307v1`, `main.tex:184-213`):

1. **Construction via balanced unshuffle contractions (`SmoothMultivector.schoutenBracket`)**:
   For `P ∈ 𝔛^{p+1}(M)` and `Q ∈ 𝔛^{q+1}(M)`, `[P, Q]_S ∈ 𝔛^{p+q+1}(M)` is constructed via
   `ofAlternatingMultiderivation` from the graded commutator of `(p + 1, q)`- and `(q + 1, p)`-
   unshuffle contractions.
2. **Graded skew-symmetry (`schoutenBracket_skew_bracket`, `schoutenBracket_skew`)**:
   `[Q, P]_S = -(-1)^{(k+1)(l+1)} [P, Q]_S` (`main.tex:192`), implying `[P, P]_S = 0` automatically
   for every multivector field `P` of odd degree `m = 2r + 1`.
3. **Reduction to the Lie bracket on vector fields (`schoutenBracket_ofVectorField`)**:
   `[X, Y]_S = [X, Y]` for `X, Y ∈ 𝔛^1(M)` (`main.tex:193`).

## Main declarations

- `Papers.«arxiv-2510.08307».SmoothMultivector.schoutenBracket`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.bracket_schoutenBracket`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.schoutenBracket_skew_bracket`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.schoutenBracket_skew`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.schoutenBracket_self_eq_zero_of_odd_order`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.schoutenBracket_ofVectorField`.

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Section 2, `main.tex:184-194`).
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

noncomputable section

namespace SmoothMultivector

section Schouten

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

private lemma strictMono_eq_of_image_eq {p N : ℕ} {f g : Fin p → Fin N}
    (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) (k : Fin p) :
    f k = g k := by
  suffices h : ∀ n (k : Fin p), k.1 = n → f k = g k from h k.1 k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k hk
    have hfk_mem : f k ∈ Finset.univ.image g :=
      him ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
    obtain ⟨m, -, hgm⟩ := Finset.mem_image.mp hfk_mem
    have hgk_mem : g k ∈ Finset.univ.image f :=
      him.symm ▸ Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
    obtain ⟨r, -, hfr⟩ := Finset.mem_image.mp hgk_mem
    by_cases hmk : m.1 < n
    · have hih := ih m.1 hmk m rfl
      have hlt : f m < f k := hf (by change m.1 < k.1; omega)
      rw [hih, hgm] at hlt
      exact (lt_irrefl _ hlt).elim
    · by_cases hrk : r.1 < n
      · have hih := ih r.1 hrk r rfl
        have hlt : g r < g k := hg (by change r.1 < k.1; omega)
        rw [← hih, hfr] at hlt
        exact (lt_irrefl _ hlt).elim
      · have hle1 : g k ≤ g m := hg.monotone (by change k.1 ≤ m.1; omega)
        have hle2 : f k ≤ f r := hf.monotone (by change k.1 ≤ r.1; omega)
        rw [hgm] at hle1
        rw [hfr] at hle2
        exact le_antisymm hle2 hle1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private lemma halfSchoutenExtra_compl_cancel {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯)
    (i : Fin (p + q + 1)) (g₁ g₂ : C^∞⟮I, M; ℝ⟯) :
    ((-1 : ℝ) ^ (p * q)) •
        ∑ s : Set.powersetCard (Fin (p + q + 1)) q, halfSchoutenExtra P Q f i g₁ g₂ s =
      ∑ t : Set.powersetCard (Fin (q + p + 1)) p,
        halfSchoutenExtra Q P (f ∘ finCongr (by omega : q + p + 1 = p + q + 1))
          (finCongr (by omega : p + q + 1 = q + p + 1) i) g₁ g₂ t := by
  let S := {s : Set.powersetCard (Fin (p + q + 1)) q // i ∉ s.val}
  let T := {t : Set.powersetCard (Fin (q + p + 1)) p //
    finCongr (by omega : p + q + 1 = q + p + 1) i ∉ t.val}
  have hsumS : ∑ s : Set.powersetCard (Fin (p + q + 1)) q, halfSchoutenExtra P Q f i g₁ g₂ s =
      ∑ s : S, halfSchoutenExtra P Q f i g₁ g₂ s.1 := by
    rw [← Finset.sum_subtype
      (Finset.univ.filter fun s : Set.powersetCard (Fin (p + q + 1)) q ↦ i ∉ s.val)
      (fun _ ↦ by simp) (fun s ↦ halfSchoutenExtra P Q f i g₁ g₂ s)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun s ↦ i ∉ s.val)]
    have hzero :
        ∑ s ∈ Finset.univ.filter (fun s : Set.powersetCard (Fin (p + q + 1)) q ↦ ¬ i ∉ s.val),
        halfSchoutenExtra P Q f i g₁ g₂ s = 0 := by
      refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hi : i ∈ s.val := by simpa using (Finset.mem_filter.mp hs).2
      simp [halfSchoutenExtra_def, hi]
    rw [hzero, add_zero]
  have hsumT : ∑ t : Set.powersetCard (Fin (q + p + 1)) p,
        halfSchoutenExtra Q P (f ∘ finCongr (by omega : q + p + 1 = p + q + 1))
          (finCongr (by omega : p + q + 1 = q + p + 1) i) g₁ g₂ t =
      ∑ t : T, halfSchoutenExtra Q P (f ∘ finCongr (by omega : q + p + 1 = p + q + 1))
        (finCongr (by omega : p + q + 1 = q + p + 1) i) g₁ g₂ t.1 := by
    rw [← Finset.sum_subtype
      (Finset.univ.filter fun t : Set.powersetCard (Fin (q + p + 1)) p ↦
        finCongr (by omega : p + q + 1 = q + p + 1) i ∉ t.val)
      (fun _ ↦ by simp) (fun t ↦ halfSchoutenExtra Q P _ _ g₁ g₂ t)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : Set.powersetCard (Fin (q + p + 1)) p ↦
        finCongr (by omega : p + q + 1 = q + p + 1) i ∉ t.val)]
    have hzero :
        ∑ t ∈ Finset.univ.filter (fun t : Set.powersetCard (Fin (q + p + 1)) p ↦
          ¬ finCongr (by omega : p + q + 1 = q + p + 1) i ∉ t.val),
        halfSchoutenExtra Q P (f ∘ finCongr (by omega : q + p + 1 = p + q + 1))
          (finCongr (by omega : p + q + 1 = q + p + 1) i) g₁ g₂ t = 0 := by
      refine Finset.sum_eq_zero fun t hs ↦ ?_
      have hi : finCongr (by omega : p + q + 1 = q + p + 1) i ∈ t.val := by
        simpa using (Finset.mem_filter.mp hs).2
      simp only [halfSchoutenExtra_def, hi, ↓reduceDIte]
    rw [hzero, add_zero]
  rw [hsumS, hsumT, Finset.smul_sum]
  refine Fintype.sum_bijective (complWithout i)
    ⟨fun s₁ s₂ h ↦ Subtype.ext (Subtype.ext (by
      have h1 := complWithout_involutive_aux i s₁
      have h2 := complWithout_involutive_aux i s₂
      rw [h] at h1
      exact h1.symm.trans h2)),
     fun t ↦ ⟨⟨⟨((Finset.univ \ t.1.val).erase
        (finCongr (by omega : p + q + 1 = q + p + 1) i)).map
        (finCongr (by omega : q + p + 1 = p + q + 1)).toEmbedding,
        by
          change (((Finset.univ \ t.1.val).erase
            (finCongr (by omega : p + q + 1 = q + p + 1) i)).map
            (finCongr (by omega : q + p + 1 = p + q + 1)).toEmbedding).card = q
          have hi : finCongr (by omega : p + q + 1 = q + p + 1) i ∈ Finset.univ \ t.1.val :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, t.2⟩
          rw [Finset.card_map, Finset.card_erase_of_mem hi, Finset.card_sdiff,
            Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
            t.1.prop]
          omega⟩, by
        simp only [Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_erase, not_exists, not_and]
        intro x hx hxi
        apply hx.1
        ext; exact (congrArg Fin.val hxi).trans (by simp)⟩, by
      apply Subtype.ext
      apply Subtype.ext
      ext x
      have h1 := Finset.ext_iff.mp
        (complWithout_involutive_aux (finCongr (by omega : p + q + 1 = q + p + 1) i) t) x
      simpa [complWithout_def] using h1⟩⟩
    _ _ fun s ↦ ?_
  let t := complWithout i s
  let f' := f ∘ finCongr (by omega : q + p + 1 = p + q + 1)
  let i' := finCongr (by omega : p + q + 1 = q + p + 1) i
  have hic_s : i ∈ (unshuffleCompl s.1).val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, s.2⟩
  have hic_t : i' ∈ (unshuffleCompl t.1).val := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, t.2⟩
  set j_s := Classical.choose ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
    (unshuffleCompl s.1) i).mpr hic_s)
  have hj_s : Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s.1) j_s = i :=
    Classical.choose_spec ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (unshuffleCompl s.1) i).mpr hic_s)
  set j_t := Classical.choose ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
    (unshuffleCompl t.1) i').mpr hic_t)
  have hj_t : Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl t.1) j_t = i' :=
    Classical.choose_spec ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
      (unshuffleCompl t.1) i').mpr hic_t)
  let π_s : Equiv.Perm (Fin (p + 1)) :=
    Equiv.ofBijective (Fin.cases j_s j_s.succAbove)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ by
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ k => exact (Fin.succAbove_ne j_s k h.symm).elim
        | succ k =>
          cases b using Fin.cases with
          | zero => exact (Fin.succAbove_ne j_s k h).elim
          | succ k' => exact congrArg Fin.succ (j_s.succAbove_right_injective h), rfl⟩)
  let π_t : Equiv.Perm (Fin (q + 1)) :=
    Equiv.ofBijective (Fin.cases j_t j_t.succAbove)
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b h ↦ by
        cases a using Fin.cases with
        | zero =>
          cases b using Fin.cases with
          | zero => rfl
          | succ k => exact (Fin.succAbove_ne j_t k h.symm).elim
        | succ k =>
          cases b using Fin.cases with
          | zero => exact (Fin.succAbove_ne j_t k h).elim
          | succ k' => exact congrArg Fin.succ (j_t.succAbove_right_injective h), rfl⟩)
  have hπs_zero : π_s 0 = j_s := Equiv.ofBijective_apply _ _ 0
  have hπs_succ : ∀ k : Fin p, π_s k.succ = j_s.succAbove k :=
    fun k ↦ Equiv.ofBijective_apply _ _ k.succ
  have hπt_zero : π_t 0 = j_t := Equiv.ofBijective_apply _ _ 0
  have hπt_succ : ∀ k : Fin q, π_t k.succ = j_t.succAbove k :=
    fun k ↦ Equiv.ofBijective_apply _ _ k.succ
  have himg_s_uc : ∀ k : Fin p,
      finCongr (by omega : q + p + 1 = p + q + 1)
        (Set.powersetCard.ofFinEmbEquiv.symm t.1 k) =
      Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s.1) (j_s.succAbove k) := by
    intro k
    have himg_eq :
        (Finset.univ.image (fun m : Fin p ↦
          Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s.1) (j_s.succAbove m))) =
        (Finset.univ.image (fun m : Fin p ↦
          finCongr (by omega : q + p + 1 = p + q + 1)
            (Set.powersetCard.ofFinEmbEquiv.symm t.1 m))) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨m, rfl⟩
        have hmem_uc :
            Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s.1) (j_s.succAbove m) ∈
            ((Finset.univ \ s.1.val).erase i) := by
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro heq
            exact Fin.succAbove_ne j_s m
              ((Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s.1)).injective
                (heq.trans hj_s.symm))
          · exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
              (unshuffleCompl s.1) _).mp ⟨j_s.succAbove m, rfl⟩
        have hmem_t : finCongr (by omega : p + q + 1 = q + p + 1)
            (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s.1) (j_s.succAbove m)) ∈
            t.1.val :=
          Finset.mem_map.mpr ⟨_, hmem_uc, rfl⟩
        obtain ⟨m', hm'⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          t.1 _).mpr hmem_t
        refine ⟨m', ?_⟩
        ext; exact (congrArg Fin.val hm').trans (by simp)
      · rintro ⟨m, rfl⟩
        have hmem_t : (Set.powersetCard.ofFinEmbEquiv.symm t.1) m ∈ t.1.val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t.1 _).mp ⟨m, rfl⟩
        simp only [t, complWithout_def, Finset.mem_map, Equiv.coe_toEmbedding] at hmem_t
        obtain ⟨y, hy, hy_eq⟩ := hmem_t
        have hy_val : finCongr (by omega : q + p + 1 = p + q + 1)
            (Set.powersetCard.ofFinEmbEquiv.symm t.1 m) = y := by
          ext; exact (congrArg Fin.val hy_eq.symm).trans (by simp)
        obtain ⟨r₀, hr₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          (unshuffleCompl s.1) y).mpr (Finset.mem_of_mem_erase hy)
        have hr₀_ne : r₀ ≠ j_s := fun h ↦ (Finset.ne_of_mem_erase hy) (hr₀.symm.trans (h ▸ hj_s))
        obtain ⟨m', hm'⟩ := Fin.exists_succAbove_eq hr₀_ne
        exact ⟨m', by rw [hm', hr₀, ← hy_val]⟩
    exact (strictMono_eq_of_image_eq
      ((Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s.1)).strictMono.comp
        (Fin.strictMono_succAbove j_s))
      ((Fin.castOrderIso (by omega : q + p + 1 = p + q + 1)).strictMono.comp
        (Set.powersetCard.ofFinEmbEquiv.symm t.1).strictMono)
      himg_eq k).symm
  have himg_t_uc : ∀ m : Fin q,
      finCongr (by omega : q + p + 1 = p + q + 1)
        (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl t.1) (j_t.succAbove m)) =
      Set.powersetCard.ofFinEmbEquiv.symm s.1 m := by
    intro m
    have himg_eq :
        (Finset.univ.image (fun r : Fin q ↦
          finCongr (by omega : q + p + 1 = p + q + 1)
            (Set.powersetCard.ofFinEmbEquiv.symm
              (unshuffleCompl t.1) (j_t.succAbove r)))) =
        (Finset.univ.image (fun r : Fin q ↦
          Set.powersetCard.ofFinEmbEquiv.symm s.1 r)) := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, rfl⟩
        have hmem_uc :
            Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl t.1) (j_t.succAbove r) ∈
            ((Finset.univ \ t.1.val).erase i') := by
          refine Finset.mem_erase.mpr ⟨?_, ?_⟩
          · intro heq
            exact Fin.succAbove_ne j_t r
              ((Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl t.1)).injective
                (heq.trans hj_t.symm))
          · exact (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
              (unshuffleCompl t.1) _).mp ⟨j_t.succAbove r, rfl⟩
        have hmem_s : finCongr (by omega : q + p + 1 = p + q + 1)
            (Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl t.1) (j_t.succAbove r)) ∈
            s.1.val := by
          rw [← complWithout_involutive_aux i s]
          exact Finset.mem_map.mpr ⟨_, hmem_uc, rfl⟩
        obtain ⟨r', hr'⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          s.1 _).mpr hmem_s
        exact ⟨r', hr'⟩
      · rintro ⟨r, rfl⟩
        have hmem_s : (Set.powersetCard.ofFinEmbEquiv.symm s.1) r ∈ s.1.val :=
          (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s.1 _).mp ⟨r, rfl⟩
        rw [← complWithout_involutive_aux i s] at hmem_s
        simp only [complWithout_def, Finset.mem_map, Equiv.coe_toEmbedding] at hmem_s
        obtain ⟨y, hy, hy_eq⟩ := hmem_s
        obtain ⟨r₀, hr₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem
          (unshuffleCompl t.1) y).mpr (Finset.mem_of_mem_erase hy)
        have hr₀_ne : r₀ ≠ j_t := fun h ↦ (Finset.ne_of_mem_erase hy) (hr₀.symm.trans (h ▸ hj_t))
        obtain ⟨r', hr'⟩ := Fin.exists_succAbove_eq hr₀_ne
        refine ⟨r', ?_⟩
        rw [hr', hr₀]
        ext; exact congrArg Fin.val hy_eq
    exact strictMono_eq_of_image_eq
      ((Fin.castOrderIso (by omega : q + p + 1 = p + q + 1)).strictMono.comp
        ((Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl t.1)).strictMono.comp
          (Fin.strictMono_succAbove j_t)))
      (Set.powersetCard.ofFinEmbEquiv.symm s.1).strictMono
      himg_eq m
  have hP_arg : ∀ u,
      Function.update (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s.1)) j_s u ∘ π_s =
      Fin.cons u (f' ∘ Set.powersetCard.ofFinEmbEquiv.symm t.1) := by
    intro u; ext r
    cases r using Fin.cases with
    | zero =>
      simp [hπs_zero]
    | succ k =>
      have hne : j_s.succAbove k ≠ j_s := Fin.succAbove_ne j_s k
      rw [Function.comp_apply, hπs_succ, Function.update_of_ne hne, Fin.cons_succ]
      simp only [Function.comp_apply, f', himg_s_uc k]
  have hQ_arg : ∀ u,
      Function.update (f' ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl t.1)) j_t u ∘ π_t =
      Fin.cons u (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s.1) := by
    intro u; ext r
    cases r using Fin.cases with
    | zero =>
      simp [hπt_zero, f']
    | succ k =>
      have hne : j_t.succAbove k ≠ j_t := Fin.succAbove_ne j_t k
      rw [Function.comp_apply, hπt_succ, Function.update_of_ne hne, Fin.cons_succ]
      simp only [Function.comp_apply, f', himg_t_uc k]
  have hsign_unshuf :
      ((-1 : ℝ) ^ (p * q)) * (Equiv.Perm.sign (unshufflePerm s.1) : ℝ) =
      (Equiv.Perm.sign (unshufflePerm t.1) : ℝ) *
        (Equiv.Perm.sign π_s : ℝ) * (Equiv.Perm.sign π_t : ℝ) := by
    let c_pq : Fin ((p + 1) + q) ≃ Fin ((q + 1) + p) :=
      finCongr (by omega : (p + 1) + q = (q + 1) + p)
    let L_s : Equiv.Perm (Fin ((p + 1) + q)) :=
      finSumFinEquiv.permCongr (π_s.sumCongr (Equiv.refl (Fin q)))
    let R_t : Equiv.Perm (Fin ((q + 1) + p)) :=
      finSumFinEquiv.permCongr (π_t.sumCongr (Equiv.refl (Fin p)))
    let e_bs : Fin ((p + 1) + q) ≃ Fin 1 ⊕ Fin (p + q) :=
      (finCongr (by omega : (p + 1) + q = 1 + (p + q))).trans finSumFinEquiv.symm
    let B_perm : Equiv.Perm (Fin ((p + 1) + q)) :=
      e_bs.symm.permCongr ((Equiv.refl (Fin 1)).sumCongr (blockSwap p q))
    have hB_sign : Equiv.Perm.sign B_perm = (-1 : ℤˣ) ^ (p * q) := by
      simp [B_perm, sign_blockSwap]
    have hperm_id :
        c_pq.permCongr ((unshufflePerm s.1) * L_s) =
        ((unshufflePerm t.1) * R_t) * (c_pq.permCongr B_perm) := by
      ext z
      rw [Equiv.permCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply,
        Equiv.Perm.coe_mul, Function.comp_apply, Equiv.permCongr_apply]
      obtain ⟨w, rfl⟩ := c_pq.surjective z
      rw [Equiv.symm_apply_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
      cases w using Fin.addCases with
      | left a =>
        cases a using Fin.cases with
        | zero =>
          have hLs0 :
              finSumFinEquiv ((π_s.sumCongr (Equiv.refl (Fin q)))
                (finSumFinEquiv.symm (Fin.castAdd q 0))) = Fin.castAdd q j_s := by
            apply Fin.ext
            have hfl : finSumFinEquiv (Sum.inl (0 : Fin (p + 1))) = Fin.castAdd q 0 := rfl
            rw [← hfl, Equiv.symm_apply_apply]
            simp [hπs_zero]
          have hB0 : c_pq (B_perm (Fin.castAdd q 0)) = Fin.castAdd p 0 := by
            have hf : e_bs (Fin.castAdd q 0) = Sum.inl 0 :=
              e_bs.eq_symm_apply.mp (by apply Fin.ext; simp [e_bs])
            have hs : e_bs.symm (Sum.inl (0 : Fin 1)) = Fin.castAdd q 0 := by
              apply Fin.ext; simp [e_bs]
            simp only [B_perm, Equiv.permCongr_apply, Equiv.symm_symm, hf,
              Equiv.sumCongr_apply, Equiv.coe_refl, id_eq, Sum.map_inl, hs]
            apply Fin.ext; simp [c_pq]
          have hRt0 :
              finSumFinEquiv ((π_t.sumCongr (Equiv.refl (Fin p)))
                (finSumFinEquiv.symm (Fin.castAdd p 0))) = Fin.castAdd p j_t := by
            apply Fin.ext
            have hfl : finSumFinEquiv (Sum.inl (0 : Fin (q + 1))) = Fin.castAdd p 0 := rfl
            rw [← hfl, Equiv.symm_apply_apply]
            simp [hπt_zero]
          simp only [R_t, Equiv.permCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply]
          rw [hLs0, hB0, hRt0]
          simp only [c_pq, finCongr_apply, Fin.val_cast]
          rw [unshufflePerm_apply s.1 (Fin.castAdd q j_s), Fin.addCases_left,
            unshufflePerm_apply t.1 (Fin.castAdd p j_t), Fin.addCases_left, hj_s, hj_t]
          rfl
        | succ k =>
          have hLsk :
              finSumFinEquiv ((π_s.sumCongr (Equiv.refl (Fin q)))
                (finSumFinEquiv.symm (Fin.castAdd q k.succ))) =
                Fin.castAdd q (j_s.succAbove k) := by
            apply Fin.ext
            have hfl : finSumFinEquiv (Sum.inl k.succ) = Fin.castAdd q k.succ := rfl
            rw [← hfl, Equiv.symm_apply_apply]
            simp [hπs_succ]
          have hBk : c_pq (B_perm (Fin.castAdd q k.succ)) = Fin.natAdd (q + 1) k := by
            have hf : e_bs (Fin.castAdd q k.succ) = Sum.inr ⟨k.1, by omega⟩ :=
              e_bs.eq_symm_apply.mp (by apply Fin.ext; simp [e_bs]; omega)
            have hs : e_bs.symm (Sum.inr (blockSwap p q ⟨k.1, by omega⟩)) =
                (⟨(q + 1) + k.1, by omega⟩ : Fin ((p + 1) + q)) := by
              apply Fin.ext; simp [e_bs, blockSwap_apply_val]; omega
            simp only [B_perm, Equiv.permCongr_apply, Equiv.symm_symm, hf,
              Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inr, hs]
            apply Fin.ext; simp [c_pq]
          have hRtk :
              finSumFinEquiv ((π_t.sumCongr (Equiv.refl (Fin p)))
                (finSumFinEquiv.symm (Fin.natAdd (q + 1) k))) = Fin.natAdd (q + 1) k := by
            apply Fin.ext
            have hfr : finSumFinEquiv (Sum.inr k) = Fin.natAdd (q + 1) k := rfl
            rw [← hfr, Equiv.symm_apply_apply]
            rfl
          simp only [R_t, Equiv.permCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply]
          rw [hLsk, hBk, hRtk]
          simp only [c_pq, finCongr_apply, Fin.val_cast]
          rw [unshufflePerm_apply s.1 (Fin.castAdd q (j_s.succAbove k)), Fin.addCases_left,
            unshufflePerm_apply t.1 (Fin.natAdd (q + 1) k), Fin.addCases_right]
          have h1 := congrArg Fin.val (himg_s_uc k)
          rw [Set.powersetCard.ofFinEmbEquiv_symm_apply,
            Set.powersetCard.ofFinEmbEquiv_symm_apply] at h1
          exact h1.symm
      | right m =>
        have hLsm :
            finSumFinEquiv ((π_s.sumCongr (Equiv.refl (Fin q)))
              (finSumFinEquiv.symm (Fin.natAdd (p + 1) m))) = Fin.natAdd (p + 1) m := by
          apply Fin.ext
          have hfr : finSumFinEquiv (Sum.inr m) = Fin.natAdd (p + 1) m := rfl
          rw [← hfr, Equiv.symm_apply_apply]
          rfl
        have hBm : c_pq (B_perm (Fin.natAdd (p + 1) m)) = Fin.castAdd p m.succ := by
          have hf : e_bs (Fin.natAdd (p + 1) m) = Sum.inr ⟨p + m.1, by omega⟩ :=
            e_bs.eq_symm_apply.mp (by apply Fin.ext; simp [e_bs]; omega)
          have hs : e_bs.symm (Sum.inr (blockSwap p q ⟨p + m.1, by omega⟩)) =
              (⟨m.1 + 1, by omega⟩ : Fin ((p + 1) + q)) := by
            apply Fin.ext; simp [e_bs, blockSwap_apply_val]; omega
          simp only [B_perm, Equiv.permCongr_apply, Equiv.symm_symm, hf,
            Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inr, hs]
          apply Fin.ext; simp [c_pq]
        have hRtm :
            finSumFinEquiv ((π_t.sumCongr (Equiv.refl (Fin p)))
              (finSumFinEquiv.symm (Fin.castAdd p m.succ))) = Fin.castAdd p (j_t.succAbove m) := by
          apply Fin.ext
          have hfl : finSumFinEquiv (Sum.inl m.succ) = Fin.castAdd p m.succ := rfl
          rw [← hfl, Equiv.symm_apply_apply]
          simp [hπt_succ]
        simp only [R_t, Equiv.permCongr_apply, Equiv.Perm.coe_mul, Function.comp_apply]
        rw [hLsm, hBm, hRtm]
        simp only [c_pq, finCongr_apply, Fin.val_cast]
        rw [unshufflePerm_apply s.1 (Fin.natAdd (p + 1) m), Fin.addCases_right,
          unshufflePerm_apply t.1 (Fin.castAdd p (j_t.succAbove m)), Fin.addCases_left]
        exact (congrArg Fin.val (himg_t_uc m)).symm
    have hsign_eq := congrArg Equiv.Perm.sign hperm_id
    simp only [map_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
      Equiv.Perm.sign_refl, mul_one, hB_sign, L_s, R_t] at hsign_eq
    have hsign_units :
        ((-1 : ℤˣ) ^ (p * q)) * Equiv.Perm.sign (unshufflePerm s.1) =
        Equiv.Perm.sign (unshufflePerm t.1) * Equiv.Perm.sign π_s * Equiv.Perm.sign π_t := by
      have h1 := congrArg (· * (Equiv.Perm.sign π_s * Equiv.Perm.sign π_t)) hsign_eq
      have h_lhs :
          Equiv.Perm.sign (unshufflePerm s.1) * Equiv.Perm.sign π_s *
            (Equiv.Perm.sign π_s * Equiv.Perm.sign π_t) =
          Equiv.Perm.sign (unshufflePerm s.1) *
            (Equiv.Perm.sign π_s * Equiv.Perm.sign π_s) * Equiv.Perm.sign π_t := by ac_rfl
      have h_rhs :
          Equiv.Perm.sign (unshufflePerm t.1) * Equiv.Perm.sign π_t * (-1 : ℤˣ) ^ (p * q) *
            (Equiv.Perm.sign π_s * Equiv.Perm.sign π_t) =
          ((-1 : ℤˣ) ^ (p * q)) * Equiv.Perm.sign (unshufflePerm t.1) *
            Equiv.Perm.sign π_s * (Equiv.Perm.sign π_t * Equiv.Perm.sign π_t) := by ac_rfl
      rw [h_lhs, h_rhs, Int.units_mul_self, Int.units_mul_self, mul_one, mul_one] at h1
      have h2 := congrArg ((-1 : ℤˣ) ^ (p * q) * · * Equiv.Perm.sign π_t) h1
      have hneg_sq : (-1 : ℤˣ) ^ (p * q) * (-1 : ℤˣ) ^ (p * q) = 1 := Int.units_mul_self _
      have h_lhs2 :
          (-1 : ℤˣ) ^ (p * q) * (Equiv.Perm.sign (unshufflePerm s.1) * Equiv.Perm.sign π_t) *
            Equiv.Perm.sign π_t =
          ((-1 : ℤˣ) ^ (p * q)) * Equiv.Perm.sign (unshufflePerm s.1) *
            (Equiv.Perm.sign π_t * Equiv.Perm.sign π_t) := by ac_rfl
      have h_rhs2 :
          (-1 : ℤˣ) ^ (p * q) *
              ((-1 : ℤˣ) ^ (p * q) * Equiv.Perm.sign (unshufflePerm t.1) * Equiv.Perm.sign π_s) *
            Equiv.Perm.sign π_t =
          ((-1 : ℤˣ) ^ (p * q) * (-1 : ℤˣ) ^ (p * q)) *
            (Equiv.Perm.sign (unshufflePerm t.1) * Equiv.Perm.sign π_s *
              Equiv.Perm.sign π_t) := by ac_rfl
      rw [h_lhs2, h_rhs2, Int.units_mul_self, hneg_sq, one_mul, mul_one] at h2
      exact h2
    have hsign_real :
        ((((-1 : ℤˣ) ^ (p * q)) * Equiv.Perm.sign (unshufflePerm s.1) : ℤˣ) : ℝ) =
        ((Equiv.Perm.sign (unshufflePerm t.1) * Equiv.Perm.sign π_s *
          Equiv.Perm.sign π_t : ℤˣ) : ℝ) := by
      exact_mod_cast hsign_units
    push_cast at hsign_real
    exact hsign_real
  change ((-1 : ℝ) ^ (p * q)) • halfSchoutenExtra P Q f i g₁ g₂ s.1 =
    halfSchoutenExtra Q P (f ∘ finCongr (by omega : q + p + 1 = p + q + 1))
      (finCongr (by omega : p + q + 1 = q + p + 1) i) g₁ g₂ t.1
  rw [halfSchoutenExtra_def, halfSchoutenExtra_def]
  simp only [s.2, t.2, ↓reduceDIte]
  have hP2 := congrArg P.bracket (hP_arg g₂)
  have hP1 := congrArg P.bracket (hP_arg g₁)
  have hQ2 := congrArg Q.bracket (hQ_arg g₂)
  have hQ1 := congrArg Q.bracket (hQ_arg g₁)
  rw [P.bracket_comp_perm] at hP2 hP1
  rw [Q.bracket_comp_perm] at hQ2 hQ1
  have hπs_sq : (Equiv.Perm.sign π_s : ℝ) * (Equiv.Perm.sign π_s : ℝ) = 1 := by
    norm_cast; simp
  have hπt_sq : (Equiv.Perm.sign π_t : ℝ) * (Equiv.Perm.sign π_t : ℝ) = 1 := by
    norm_cast; simp
  have hP2' :
      P.bracket (Function.update
        (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s.1)) j_s g₂) =
      (Equiv.Perm.sign π_s : ℝ) •
        P.bracket (Fin.cons g₂ (f' ∘ Set.powersetCard.ofFinEmbEquiv.symm t.1)) := by
    rw [← hP2, smul_smul, hπs_sq, one_smul]
  have hP1' :
      P.bracket (Function.update
        (f ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl s.1)) j_s g₁) =
      (Equiv.Perm.sign π_s : ℝ) •
        P.bracket (Fin.cons g₁ (f' ∘ Set.powersetCard.ofFinEmbEquiv.symm t.1)) := by
    rw [← hP1, smul_smul, hπs_sq, one_smul]
  have hQ2' :
      Q.bracket (Function.update
        (f' ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl t.1)) j_t g₂) =
      (Equiv.Perm.sign π_t : ℝ) •
        Q.bracket (Fin.cons g₂ (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s.1)) := by
    rw [← hQ2, smul_smul, hπt_sq, one_smul]
  have hQ1' :
      Q.bracket (Function.update
        (f' ∘ Set.powersetCard.ofFinEmbEquiv.symm (unshuffleCompl t.1)) j_t g₁) =
      (Equiv.Perm.sign π_t : ℝ) •
        Q.bracket (Fin.cons g₁ (f ∘ Set.powersetCard.ofFinEmbEquiv.symm s.1)) := by
    rw [← hQ1, smul_smul, hπt_sq, one_smul]
  rw [hP2', hP1', hQ2', hQ1']
  have hcoeff :
      ((-1 : ℝ) ^ (p * q)) * (Equiv.Perm.sign (unshufflePerm s.1) : ℝ) *
        (Equiv.Perm.sign π_s : ℝ) =
      (Equiv.Perm.sign (unshufflePerm t.1) : ℝ) * (Equiv.Perm.sign π_t : ℝ) := by
    rw [hsign_unshuf]
    calc
      (Equiv.Perm.sign (unshufflePerm t.1) : ℝ) * (Equiv.Perm.sign π_s : ℝ) *
          (Equiv.Perm.sign π_t : ℝ) * (Equiv.Perm.sign π_s : ℝ)
        = (Equiv.Perm.sign (unshufflePerm t.1) : ℝ) * (Equiv.Perm.sign π_t : ℝ) *
            ((Equiv.Perm.sign π_s : ℝ) * (Equiv.Perm.sign π_s : ℝ)) := by ring
      _ = (Equiv.Perm.sign (unshufflePerm t.1) : ℝ) * (Equiv.Perm.sign π_t : ℝ) := by
            rw [hπs_sq, mul_one]
  simp only [smul_add, smul_smul, smul_mul_assoc, ← mul_assoc, hcoeff]
  rw [mul_comm (P.bracket _), mul_comm (P.bracket _), add_comm]

/-- The **Schouten–Nijenhuis bracket** `[P, Q]_S ∈ 𝔛^{p+q+1}(M)` of a smooth `(p + 1)`-multivector
field `P` and a smooth `(q + 1)`-multivector field `Q` (`main.tex:184-205`). -/
def schoutenBracket {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) : SmoothMultivector I M (p + q + 1) :=
  ofAlternatingMultiderivation
    (fun f ↦
      -halfSchouten P Q f +
        ((-1 : ℝ) ^ (p * q)) • halfSchouten Q P (f ∘ finCongr (by omega : q + p + 1 = p + q + 1)))
    (fun f a b hab hf ↦ by
      have h1 := halfSchouten_eq_zero_of_eq P Q f hab hf
      have hab' : finCongr (by omega : p + q + 1 = q + p + 1) a ≠
          finCongr (by omega : p + q + 1 = q + p + 1) b :=
        fun h ↦ hab ((finCongr _).injective h)
      have hf' : (f ∘ finCongr (by omega : q + p + 1 = p + q + 1))
          (finCongr (by omega : p + q + 1 = q + p + 1) a) =
          (f ∘ finCongr (by omega : q + p + 1 = p + q + 1))
          (finCongr (by omega : p + q + 1 = q + p + 1) b) := by
        simpa using hf
      have h2 := halfSchouten_eq_zero_of_eq Q P
        (f ∘ finCongr (by omega : q + p + 1 = p + q + 1)) hab' hf'
      rw [h1, h2, neg_zero, smul_zero, add_zero])
    (fun f i g₁ g₂ ↦ by
      have hupd : ∀ u,
          (Function.update f i u) ∘ finCongr (by omega : q + p + 1 = p + q + 1) =
          Function.update (f ∘ finCongr (by omega : q + p + 1 = p + q + 1))
            (finCongr (by omega : p + q + 1 = q + p + 1) i) u := by
        intro u; ext r
        simp only [Function.comp_apply, Function.update_apply, ← Equiv.eq_symm_apply]
        rfl
      rw [halfSchouten_update_add, hupd, hupd, hupd, halfSchouten_update_add, smul_add]
      abel)
    (fun f i c g ↦ by
      have hupd : ∀ u,
          (Function.update f i u) ∘ finCongr (by omega : q + p + 1 = p + q + 1) =
          Function.update (f ∘ finCongr (by omega : q + p + 1 = p + q + 1))
            (finCongr (by omega : p + q + 1 = q + p + 1) i) u := by
        intro u; ext r
        simp only [Function.comp_apply, Function.update_apply, ← Equiv.eq_symm_apply]
        rfl
      rw [halfSchouten_update_smul, hupd, hupd, halfSchouten_update_smul, smul_comm, smul_add,
        smul_neg])
    (fun f i g₁ g₂ ↦ by
      have hupd : ∀ u,
          (Function.update f i u) ∘ finCongr (by omega : q + p + 1 = p + q + 1) =
          Function.update (f ∘ finCongr (by omega : q + p + 1 = p + q + 1))
            (finCongr (by omega : p + q + 1 = q + p + 1) i) u := by
        intro u; ext r
        simp only [Function.comp_apply, Function.update_apply, ← Equiv.eq_symm_apply]
        rfl
      rw [halfSchouten_update_mul, hupd, hupd, hupd, halfSchouten_update_mul]
      rw [← halfSchoutenExtra_compl_cancel P Q f i g₁ g₂]
      have hsq : (-1 : ℝ) ^ (p * q) * (-1 : ℝ) ^ (p * q) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      rw [mul_add, mul_add]
      simp only [smul_add, smul_smul, hsq, one_smul, mul_smul_comm, mul_neg]
      abel)

/-- Evaluation of `[P, Q]_S` on `(p + q + 1)` smooth functions. -/
theorem bracket_schoutenBracket {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯) :
    (P.schoutenBracket Q).bracket f =
      -halfSchouten P Q f +
        ((-1 : ℝ) ^ (p * q)) • halfSchouten Q P (f ∘ finCongr (by omega : q + p + 1 = p + q + 1)) :=
  bracket_ofAlternatingMultiderivation _ _ _ _ _ f

/-- **Graded skew-symmetry of the Schouten–Nijenhuis bracket** (`main.tex:192`):
`[Q, P]_S = -(-1)^{(k+1)(l+1)} [P, Q]_S` for `k = p + 1` and `l = q + 1`. -/
theorem schoutenBracket_skew_bracket {p q : ℕ} (P : SmoothMultivector I M (p + 1))
    (Q : SmoothMultivector I M (q + 1)) (f : Fin (p + q + 1) → C^∞⟮I, M; ℝ⟯) :
    (Q.schoutenBracket P).bracket (f ∘ finCongr (by omega : q + p + 1 = p + q + 1)) =
      -((-1 : ℝ) ^ (((p + 1) + 1) * ((q + 1) + 1))) • (P.schoutenBracket Q).bracket f := by
  rw [bracket_schoutenBracket, bracket_schoutenBracket]
  have hcomp :
      (f ∘ finCongr (by omega : q + p + 1 = p + q + 1)) ∘
        finCongr (by omega : p + q + 1 = q + p + 1) = f := by
    ext r; rfl
  rw [hcomp]
  have hsign : (-1 : ℝ) ^ (((p + 1) + 1) * ((q + 1) + 1)) = (-1 : ℝ) ^ (p * q) := by
    have hexp : ((p + 1) + 1) * ((q + 1) + 1) = p * q + 2 * (p + q + 2) := by ring
    rw [hexp, pow_add, pow_mul]
    norm_num
  have hqp : (-1 : ℝ) ^ (q * p) = (-1 : ℝ) ^ (p * q) := by rw [Nat.mul_comm]
  rw [hsign, hqp]
  have hsq : (-1 : ℝ) ^ (p * q) * (-1 : ℝ) ^ (p * q) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  simp only [smul_add, smul_neg, smul_smul, neg_smul, neg_mul, hsq, one_smul]
  abel

/-- Equal-degree graded skew-symmetry: `[Q, P]_S = -(-1)^{m^2} [P, Q]_S` for `P, Q ∈ 𝔛^m(M)`
with `m = p + 1`. -/
theorem schoutenBracket_skew {p : ℕ} (P Q : SmoothMultivector I M (p + 1)) :
    Q.schoutenBracket P = -((-1 : ℝ) ^ (((p + 1) + 1) * ((p + 1) + 1))) • P.schoutenBracket Q := by
  refine ext_of_bracket_eq fun f ↦ ?_
  have h := schoutenBracket_skew_bracket P Q f
  have hrefl : finCongr (by omega : p + p + 1 = p + p + 1) = Equiv.refl _ := by
    ext r; rfl
  simpa [hrefl] using h

/-- For any odd-order multivector field `P ∈ 𝔛^{2r+1}(M)`, `[P, P]_S = 0` holds automatically
(`main.tex:218-221`). -/
theorem schoutenBracket_self_eq_zero_of_odd_order {r : ℕ}
    (P : SmoothMultivector I M ((2 * r) + 1)) :
    P.schoutenBracket P = 0 := by
  have h := schoutenBracket_skew P P
  have hsign : (-1 : ℝ) ^ (((2 * r + 1) + 1) * ((2 * r + 1) + 1)) = 1 := by
    have heven : Even (((2 * r + 1) + 1) * ((2 * r + 1) + 1)) := ⟨(r + 1) * (2 * r + 2), by ring⟩
    exact heven.neg_one_pow
  rw [hsign, neg_one_smul] at h
  refine SmoothMultivector.ext (funext fun x ↦ ?_)
  have hx : (P.schoutenBracket P) x = (-P.schoutenBracket P) x := congrArg (fun Q ↦ Q x) h
  have h2 : (2 : ℝ) • (P.schoutenBracket P) x = 0 := by
    rw [two_smul]
    nth_rw 2 [hx]
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- On vector fields (`𝔛^1(M)`), the Schouten–Nijenhuis bracket coincides with the standard
Lie bracket (`main.tex:193`). -/
@[simp, grind =]
theorem schoutenBracket_ofVectorField (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (ofVectorField X).schoutenBracket (ofVectorField Y) =
      ofVectorField ⟨VectorField.mlieBracket I X Y,
        contMDiff_mlieBracket X.contMDiff Y.contMDiff⟩ := by
  refine ext_of_bracket_eq fun f ↦ ?_
  rw [bracket_schoutenBracket]
  simp only [Nat.zero_mul, pow_zero, one_smul, halfSchouten_def, halfSchoutenSummand_def]
  have hempty : (∅ : Finset (Fin 1)) ∈ Set.powersetCard (Fin 1) 0 := by simp
  have huniv : (Finset.univ : Finset (Set.powersetCard (Fin 1) 0)) = {⟨∅, hempty⟩} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Subtype.ext
    exact Finset.card_eq_zero.mp s.prop
  rw [huniv, Finset.sum_singleton, Finset.sum_singleton]
  have hsign0 : Equiv.Perm.sign (unshufflePerm (p := 0) (q := 0) ⟨∅, hempty⟩) = 1 := by
    have hid : unshufflePerm (p := 0) (q := 0) ⟨∅, hempty⟩ = 1 := by
      ext y; fin_cases y
      simp
    rw [hid, map_one]
  rw [hsign0]
  simp only [Units.val_one, Int.cast_one, one_smul]
  have hcons_eq : ∀ (h : C^∞⟮I, M; ℝ⟯) (g : Fin 0 → C^∞⟮I, M; ℝ⟯),
      Fin.cons h g = fun _ : Fin 1 ↦ h := by
    intro h g; ext i; fin_cases i; rfl
  have hcomp_eq : ∀ (u : Fin 1 → C^∞⟮I, M; ℝ⟯)
      (e : Fin 1 → Fin 1), u ∘ e = fun _ : Fin 1 ↦ u 0 := by
    intro u e; ext i; fin_cases i
    have he0 : e 0 = 0 := Subsingleton.elim _ _
    simp [he0]
  rw [hcons_eq, hcons_eq, hcomp_eq, hcomp_eq,
    bracket_ofVectorField, bracket_ofVectorField,
    bracket_ofVectorField, bracket_ofVectorField, bracket_ofVectorField]
  ext x
  simp only [ContMDiffMap.coe_add, ContMDiffMap.coe_neg, Pi.add_apply, Pi.neg_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply]
  dsimp only [ContMDiffSection.coeFn_mk]
  have hlie := Derivation.vectorField_lie (I := I) (vectorFieldDerivation X)
    (vectorFieldDerivation Y) x
  have hX : (vectorFieldDerivation X).vectorField = ⇑X :=
    funext X.vectorField_vectorFieldDerivation
  have hY : (vectorFieldDerivation Y).vectorField = ⇑Y :=
    funext Y.vectorField_vectorFieldDerivation
  rw [hX, hY] at hlie
  rw [← hlie, Derivation.mvfderiv_vectorField, Derivation.commutator_apply,
    ContMDiffMap.coe_sub, Pi.sub_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply]
  simp only [Function.comp_apply]
  have hfc0 : (finCongr (by omega : 0 + 0 + 1 = 0 + 0 + 1)) (0 : Fin 1) = 0 := rfl
  rw [hfc0]
  ring

end Schouten

end SmoothMultivector

end

end Papers.arxiv_2510_08307
