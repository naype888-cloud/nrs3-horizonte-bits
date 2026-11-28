<div lang="fr">

<div align="center">

<picture><source media="(prefers-color-scheme: dark)" srcset="assets/oscuro/logo_horizon_bits.png"><img src="assets/claro/logo_horizon_bits.png" alt="Un carré parfait dont l'intérieur contient des bits : au centre un bit d'entropie log 2 ; en haut la vitesse limite c, en bas la constante de cohérence C_N, à gauche la dimension d supérieure ou égale à 4, à droite l'échelle de Planck ℓ_P ; légende : l'aire du bit égale 4 ℓ_P² log 2, aire de la fibre." width="520"></picture>

# NRS³ · Horizon des bits

### Des bits sur la frontière, et la frontière des bits

**Eduardo Nava Hernández**  
*Vérification formelle en Lean 4 · `0 sorry` · axiomes canoniques du noyau*

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.34.0-blue.svg?style=flat-square)](https://leanprover.github.io/)
[![Mathlib](https://img.shields.io/badge/Mathlib-vérifié-2ea44f.svg?style=flat-square)](https://github.com/leanprover-community/mathlib4)
[![Kernel Status](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20ZFC-brightgreen.svg?style=flat-square)](Verification/Axioms.lean)

</div>

---

## ⚡ Résumé formel

Ce dépôt réunit en un seul projet deux dépôts déjà vérifiés, `nrs3-bekenstein` (combien de bits tient une frontière) et `nrs3-de-sitter` (l'horizon dont l'entropie fixe la constante cosmologique Λ), et y ajoute la chaîne de masse de la fibre issue du dépôt de Yang-Mills. Un seul seuil gouverne les quatre : la dimension d ≥ 4.

* En dimension d ∈ {2, 3}, la constante de cohérence vaut C_N = 1, le quantum est nul et la masse de la fibre est nulle : aucune frontière n'existe.
* Dès d ≥ 4, C_N > 1, le quantum est strictement positif, la masse de la fibre vaut C_N² − 1 > 0, et chaque coupe de frontière porte au moins un bit d'aire 4 ℓ_P² log 2.
* L'entropie de l'horizon du cube ouvert majore l'entropie des bits, et la limite opérationnelle d'un bit majore la constante cosmologique Λ.

Le fichier d'assemblage est [`NRS3Horizonte/BitsFronteras.lean`](NRS3Horizonte/BitsFronteras.lean) ; le pont vers la masse de la fibre est [`NRS3HorizonteYM.lean`](NRS3HorizonteYM.lean).

---

## 🧱 Théorèmes de l'assemblage

| Théorème | Énoncé |
|:---|:---|
| `frontier_iff` | Un quantum a un défaut nul exactement en d = 2 ou d = 3. |
| `coherence_limit_iff` | C_N(d) = 1 exactement en d = 2 ou d = 3. |
| `vacuum_strictly_positive_four` | Pour le cube 4 × 4 × 4, 0 < plancher < déterminant de Σ : positivité stricte du vide. |
| `single_bit_le_transverseEntropy` | Une coupe de dy · dz · k bits porte une entropie au moins égale à log 2. |
| `bits_on_boundary_of_rupture` | Dès d ≥ 4 : défaut positif, aire de coupe au moins 4 ℓ_P² log 2, entropie au moins log 2. |
| `fiber_bit_of_rupture` | Dès d ≥ 4 : C_N > 1, quantum positif, et l'aire du bit est celle de la fibre. |
| `transverseCount_eq` | Le nombre de bits d'une coupe est l'aire transverse de Sitter multipliée par k. |
| `cubeEntropy_ge_transverseEntropy` | L'entropie de l'horizon du cube majore l'entropie des bits de Bekenstein. |
| `cubeCosmologicalConstant_le_operational` | Λ du cube est majorée par 3π / (ℓ² · entropie des bits). |

## 🔗 Pont vers la masse de la fibre

| Théorème | Énoncé |
|:---|:---|
| `massSq_eq` | La masse carrée de la fibre vaut C_N² − 1. |
| `massSq_zero_of_two_three` | Elle est nulle en d ∈ {2, 3}. |
| `mass_defect_bit_chain` | Dès d ≥ 4 : plancher de masse, défaut positif, aire du bit et entropie, dans un seul énoncé. |
| `gap_and_bits` | L'écart spectral de masse total de Yang-Mills est strictement positif, avec la même positivité pour la fibre, le défaut et le bit. |

---

## 🔒 Vérification

Les fichiers [`Verification/Axioms.lean`](Verification/Axioms.lean) et [`Verification/AxiomsYM.lean`](Verification/AxiomsYM.lean) impriment les axiomes de chaque théorème ci-dessus. Seuls `propext`, `Classical.choice` et `Quot.sound` apparaissent ; aucun axiome n'est déclaré et le code ne contient aucun `sorry`.

```bash
lake build
lake env lean Verification/Axioms.lean
lake env lean Verification/AxiomsYM.lean
```

## 📂 Provenance des fichiers

* `NRS3Bekenstein/` et `NRS3DeSitter/` : copies sans modification des dépôts `nrs3-bekenstein` et `nrs3-de-sitter`.
* `FibreSurgery.lean`, `FibreBand.lean`, `SpectralGap.lean`, `TreeBound.lean`, `PolymerBound.lean`, `Z2AreaLaw.lean`, `AreaBound.lean`, `AreaLawBound.lean`, `CubeAreaLaw.lean`, `SurgeryGapClosure.lean` : copies sans modification des fichiers du dépôt de Yang-Mills nécessaires à `totalPhysicalGap_pos`.
* `NRS3Horizonte/BitsFronteras.lean` et `NRS3HorizonteYM.lean` : fichiers nouveaux de cet assemblage.

La bibliothèque `NavaRobertsonIndependent` est récupérée à la révision `354921a` indiquée dans [`lakefile.toml`](lakefile.toml).

## 📜 Licence

Licence NRS non commerciale 1.0.0 : voir [`LICENSE`](LICENSE).

</div>
