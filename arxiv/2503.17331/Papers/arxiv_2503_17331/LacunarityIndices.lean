module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Tellez, Enrique Torres-Giese, "A
   Topological Data Analysis Framework for Quantifying Necrosis in Glioblastomas",
   arXiv:2503.17331, https://arxiv.org/abs/2503.17331. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17331.InteriorFunction

/-!
# Section 3 of arXiv:2503.17331: Subcomplex Lacunarity and Necrosis Indices

This module formalizes Section 3 (*Indices for measuring the shape of necrosis*, Definitions
3.1–3.2) of Francisco Téllez and Enrique Torres-Giese, *A Topological Data Analysis Framework for
Quantifying Necrosis in Glioblastomas* (`arXiv:2503.17331v1`), over all of $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)` with `1 ≤ n`):

- **Subcomplex lacunarity** (`subcomplexLacunarity`, Definition 3.1):
  $$\omega(K, S) = \frac{\int_{\mathbb{R}^n} I_S(x)\,dx}{\int_{\mathbb{R}^n} I_K(x)\,dx}$$
  when $\int_{\mathbb{R}^n} I_K(x)\,dx > 0$, and $0$ otherwise.
- **Primary and secondary necrosis indices** (Definition 3.2):
  necrotic lacunarity $\eta = \omega(K, N)$ (`necroticLacunarity`),
  tumour mass lacunarity $\tau = \omega(K, E)$ (`tumourMassLacunarity`),
  lacunarity disorder $\sigma = \tau - \eta$ (`lacunarityDisorder`),
  lacunarity polarity $\rho = (\tau + \eta) / 2$ (`lacunarityPolarity`), and
  the primary index diagram vector $(\tau, \eta)$ (`primaryIndexVector`).
- **Unconditional range and monotonicity properties**: nonnegativity
  (`subcomplexLacunarity_nonneg`), upper bound $\omega(K, S) \le 1$ and containment in $[0, 1]$
  under subcomplex inclusion $S \le K$ (`subcomplexLacunarity_le_one`,
  `subcomplexLacunarity_mem_Icc`), monotonicity in $S$ (`subcomplexLacunarity_mono`),
  normalization $\omega(K, K) = 1$ (`subcomplexLacunarity_self`,
  `subcomplexLacunarity_self_of_nonempty_interior`), vanishing when $\mathrm{int}(S) = \emptyset$
  (`subcomplexLacunarity_eq_zero_of_interior_empty`), containment of $(\tau, \eta)$ in $[0, 1]^2$
  (`primaryIndexVector_mem_unitSquare`), and the sharp range bounds $\sigma \in [-1, 1]$
  (`lacunarityDisorder_mem_Icc`) and $\rho \in [0, 1]$ (`lacunarityPolarity_mem_Icc`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_17331

open MeasureTheory

/-! ### Subcomplex Lacunarity and Primary / Secondary Indices -/

section LacunarityDefinitions

variable {n : ℕ}

/-- Subcomplex lacunarity over $\mathbb{R}^n$:
$$\omega(K, S) = \frac{\int_{\mathbb{R}^n} I_S(x)\,dx}{\int_{\mathbb{R}^n} I_K(x)\,dx}$$
when $\int_{\mathbb{R}^n} I_K(x)\,dx > 0$, and $0$ otherwise. -/
noncomputable def subcomplexLacunarity (hn : 1 ≤ n)
    (K S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hS : S.faces.Finite) : ℝ :=
  if 0 < ∫ x : EuclideanSpace ℝ (Fin n), interiorFunction hn K hK x then
    (∫ x : EuclideanSpace ℝ (Fin n), interiorFunction hn S hS x) /
      (∫ x : EuclideanSpace ℝ (Fin n), interiorFunction hn K hK x)
  else 0

/-- Definitional unfolding of `subcomplexLacunarity`. -/
lemma subcomplexLacunarity_def (hn : 1 ≤ n)
    (K S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hS : S.faces.Finite) :
    subcomplexLacunarity hn K S hK hS =
      if 0 < ∫ x : EuclideanSpace ℝ (Fin n), interiorFunction hn K hK x then
        (∫ x : EuclideanSpace ℝ (Fin n), interiorFunction hn S hS x) /
          (∫ x : EuclideanSpace ℝ (Fin n), interiorFunction hn K hK x)
      else 0 := by rfl

/-- Evaluation of `subcomplexLacunarity` when the ambient interior-function integral is strictly
positive. -/
lemma subcomplexLacunarity_of_pos (hn : 1 ≤ n)
    (K S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hS : S.faces.Finite)
    (hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), interiorFunction hn K hK x) :
    subcomplexLacunarity hn K S hK hS =
      (∫ x : EuclideanSpace ℝ (Fin n), interiorFunction hn S hS x) /
        (∫ x : EuclideanSpace ℝ (Fin n), interiorFunction hn K hK x) := by
  rw [subcomplexLacunarity_def, ite_eq_left_iff.mpr fun h ↦ absurd hpos h]

/-- Evaluation of `subcomplexLacunarity` when the ambient interior-function integral is
nonpositive. -/
lemma subcomplexLacunarity_of_nonpos (hn : 1 ≤ n)
    (K S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hS : S.faces.Finite)
    (hnonpos : ∫ x : EuclideanSpace ℝ (Fin n), interiorFunction hn K hK x ≤ 0) :
    subcomplexLacunarity hn K S hK hS = 0 := by
  rw [subcomplexLacunarity_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnonpos.not_gt]

/-- Necrotic lacunarity index $\eta = \omega(K, N)$ of a necrotic subcomplex $N \le K$. -/
noncomputable def necroticLacunarity (hn : 1 ≤ n)
    (K N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hN : N.faces.Finite) : ℝ :=
  subcomplexLacunarity hn K N hK hN

/-- Definitional unfolding of `necroticLacunarity`. -/
lemma necroticLacunarity_def (hn : 1 ≤ n)
    (K N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hN : N.faces.Finite) :
    necroticLacunarity hn K N hK hN = subcomplexLacunarity hn K N hK hN := by rfl

/-- Tumour mass lacunarity index $\tau = \omega(K, E)$ of an enhanced subcomplex $E \le K$. -/
noncomputable def tumourMassLacunarity (hn : 1 ≤ n)
    (K E : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hE : E.faces.Finite) : ℝ :=
  subcomplexLacunarity hn K E hK hE

/-- Definitional unfolding of `tumourMassLacunarity`. -/
lemma tumourMassLacunarity_def (hn : 1 ≤ n)
    (K E : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hE : E.faces.Finite) :
    tumourMassLacunarity hn K E hK hE = subcomplexLacunarity hn K E hK hE := by rfl

/-- Lacunarity disorder index $\sigma = \tau - \eta$. -/
noncomputable def lacunarityDisorder (hn : 1 ≤ n)
    (K E N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hE : E.faces.Finite) (hN : N.faces.Finite) : ℝ :=
  tumourMassLacunarity hn K E hK hE - necroticLacunarity hn K N hK hN

/-- Definitional unfolding of `lacunarityDisorder`. -/
lemma lacunarityDisorder_def (hn : 1 ≤ n)
    (K E N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hE : E.faces.Finite) (hN : N.faces.Finite) :
    lacunarityDisorder hn K E N hK hE hN =
      tumourMassLacunarity hn K E hK hE - necroticLacunarity hn K N hK hN := by rfl

/-- Lacunarity polarity index $\rho = (\tau + \eta) / 2$. -/
noncomputable def lacunarityPolarity (hn : 1 ≤ n)
    (K E N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hE : E.faces.Finite) (hN : N.faces.Finite) : ℝ :=
  (tumourMassLacunarity hn K E hK hE + necroticLacunarity hn K N hK hN) / 2

/-- Definitional unfolding of `lacunarityPolarity`. -/
lemma lacunarityPolarity_def (hn : 1 ≤ n)
    (K E N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hE : E.faces.Finite) (hN : N.faces.Finite) :
    lacunarityPolarity hn K E N hK hE hN =
      (tumourMassLacunarity hn K E hK hE + necroticLacunarity hn K N hK hN) / 2 := by rfl

/-- Primary index diagram vector $(\tau, \eta) \in \mathbb{R}^2$. -/
noncomputable def primaryIndexVector (hn : 1 ≤ n)
    (K E N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hE : E.faces.Finite) (hN : N.faces.Finite) : ℝ × ℝ :=
  (tumourMassLacunarity hn K E hK hE, necroticLacunarity hn K N hK hN)

/-- Definitional unfolding of `primaryIndexVector`. -/
lemma primaryIndexVector_def (hn : 1 ≤ n)
    (K E N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hE : E.faces.Finite) (hN : N.faces.Finite) :
    primaryIndexVector hn K E N hK hE hN =
      (tumourMassLacunarity hn K E hK hE, necroticLacunarity hn K N hK hN) := by rfl

end LacunarityDefinitions

/-! ### Range, Monotonicity, and Normalization Properties -/

section RangeProperties

variable {n : ℕ}

/-- Subcomplex lacunarity is always nonnegative. -/
theorem subcomplexLacunarity_nonneg (hn : 1 ≤ n)
    (K S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hS : S.faces.Finite) :
    0 ≤ subcomplexLacunarity hn K S hK hS := by
  rw [subcomplexLacunarity_def]
  split_ifs with hpos
  · exact div_nonneg (integral_interiorFunction_nonneg hn S hS) hpos.le
  · exact le_rfl

/-- For any finite subcomplex $S \le K$, subcomplex lacunarity satisfies $\omega(K, S) \le 1$. -/
theorem subcomplexLacunarity_le_one (hn : 1 ≤ n)
    (K S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hS : S.faces.Finite) (hSK : S ≤ K) :
    subcomplexLacunarity hn K S hK hS ≤ 1 := by
  rw [subcomplexLacunarity_def]
  split_ifs with hpos
  · exact (div_le_one hpos).mpr (integral_interiorFunction_mono hn hS hK hSK)
  · exact zero_le_one

/-- For any finite subcomplex $S \le K$, subcomplex lacunarity lies in $[0, 1]$. -/
theorem subcomplexLacunarity_mem_Icc (hn : 1 ≤ n)
    (K S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hS : S.faces.Finite) (hSK : S ≤ K) :
    subcomplexLacunarity hn K S hK hS ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨subcomplexLacunarity_nonneg hn K S hK hS, subcomplexLacunarity_le_one hn K S hK hS hSK⟩

/-- Subcomplex lacunarity is monotone in the subcomplex argument: if $S_1 \le S_2$, then
$\omega(K, S_1) \le \omega(K, S_2)$. -/
theorem subcomplexLacunarity_mono (hn : 1 ≤ n)
    (K S₁ S₂ : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hS₁ : S₁.faces.Finite) (hS₂ : S₂.faces.Finite)
    (h₁₂ : S₁ ≤ S₂) :
    subcomplexLacunarity hn K S₁ hK hS₁ ≤ subcomplexLacunarity hn K S₂ hK hS₂ := by
  rw [subcomplexLacunarity_def, subcomplexLacunarity_def]
  split_ifs with hpos
  · exact div_le_div_of_nonneg_right (integral_interiorFunction_mono hn hS₁ hS₂ h₁₂) hpos.le
  · exact le_rfl

/-- When the ambient interior-function integral is strictly positive, $\omega(K, K) = 1$. -/
theorem subcomplexLacunarity_self (hn : 1 ≤ n)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite)
    (hpos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), interiorFunction hn K hK x) :
    subcomplexLacunarity hn K K hK hK = 1 := by
  rw [subcomplexLacunarity_of_pos hn K K hK hK hpos, div_self hpos.ne']

/-- When the geometric realization of $K$ has nonempty topological interior, $\omega(K, K) = 1$. -/
theorem subcomplexLacunarity_self_of_nonempty_interior (hn : 1 ≤ n)
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hne : (interior K.space).Nonempty) :
    subcomplexLacunarity hn K K hK hK = 1 :=
  subcomplexLacunarity_self hn K hK
    ((integral_interiorFunction_pos_iff_nonempty_interior hn K hK).mpr hne)

/-- Whenever the geometric realization of $S$ has empty topological interior,
$\omega(K, S) = 0$. -/
theorem subcomplexLacunarity_eq_zero_of_interior_empty (hn : 1 ≤ n)
    (K S : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hS : S.faces.Finite) (hemp : interior S.space = ∅) :
    subcomplexLacunarity hn K S hK hS = 0 := by
  have hzero : interiorFunction hn S hS = fun _ ↦ 0 := by
    ext x
    have hx : x ∉ interior S.space := by simp [hemp]
    exact interiorFunction_eq_zero_of_notMem_interior hn S hS hx
  rw [subcomplexLacunarity_def, hzero, integral_zero, zero_div, ite_self]

/-- For any finite subcomplex $N \le K$, necrotic lacunarity satisfies $\eta \in [0, 1]$. -/
theorem necroticLacunarity_mem_Icc (hn : 1 ≤ n)
    (K N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hN : N.faces.Finite) (hNK : N ≤ K) :
    necroticLacunarity hn K N hK hN ∈ Set.Icc (0 : ℝ) 1 := by
  rw [necroticLacunarity_def]
  exact subcomplexLacunarity_mem_Icc hn K N hK hN hNK

/-- For any finite subcomplex $E \le K$, tumour mass lacunarity satisfies $\tau \in [0, 1]$. -/
theorem tumourMassLacunarity_mem_Icc (hn : 1 ≤ n)
    (K E : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hE : E.faces.Finite) (hEK : E ≤ K) :
    tumourMassLacunarity hn K E hK hE ∈ Set.Icc (0 : ℝ) 1 := by
  rw [tumourMassLacunarity_def]
  exact subcomplexLacunarity_mem_Icc hn K E hK hE hEK

/-- For finite subcomplexes $E \le K$ and $N \le K$, the primary index vector $(\tau, \eta)$ lies
in the unit square $[0, 1]^2$. -/
theorem primaryIndexVector_mem_unitSquare (hn : 1 ≤ n)
    (K E N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hE : E.faces.Finite) (hN : N.faces.Finite)
    (hEK : E ≤ K) (hNK : N ≤ K) :
    primaryIndexVector hn K E N hK hE hN ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
  rw [primaryIndexVector_def]
  exact ⟨tumourMassLacunarity_mem_Icc hn K E hK hE hEK,
    necroticLacunarity_mem_Icc hn K N hK hN hNK⟩

/-- For finite subcomplexes $E \le K$ and $N \le K$, lacunarity disorder $\sigma = \tau - \eta$
lies in $[-1, 1]$. -/
theorem lacunarityDisorder_mem_Icc (hn : 1 ≤ n)
    (K E N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hE : E.faces.Finite) (hN : N.faces.Finite)
    (hEK : E ≤ K) (hNK : N ≤ K) :
    lacunarityDisorder hn K E N hK hE hN ∈ Set.Icc (-1 : ℝ) 1 := by
  have hτ := tumourMassLacunarity_mem_Icc hn K E hK hE hEK
  have hη := necroticLacunarity_mem_Icc hn K N hK hN hNK
  rw [lacunarityDisorder_def]
  exact ⟨by linarith [hτ.1, hη.2], by linarith [hτ.2, hη.1]⟩

/-- For finite subcomplexes $E \le K$ and $N \le K$, lacunarity polarity
$\rho = (\tau + \eta) / 2$ lies in $[0, 1]$. -/
theorem lacunarityPolarity_mem_Icc (hn : 1 ≤ n)
    (K E N : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin n)))
    (hK : K.faces.Finite) (hE : E.faces.Finite) (hN : N.faces.Finite)
    (hEK : E ≤ K) (hNK : N ≤ K) :
    lacunarityPolarity hn K E N hK hE hN ∈ Set.Icc (0 : ℝ) 1 := by
  have hτ := tumourMassLacunarity_mem_Icc hn K E hK hE hEK
  have hη := necroticLacunarity_mem_Icc hn K N hK hN hNK
  rw [lacunarityPolarity_def]
  exact ⟨by linarith [hτ.1, hη.1], by linarith [hτ.2, hη.2]⟩

end RangeProperties

end Papers.arxiv_2503_17331

end
