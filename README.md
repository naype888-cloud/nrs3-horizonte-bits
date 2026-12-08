<div lang="fr">

<div align="center">

# <picture><source media="(prefers-color-scheme: dark)" srcset="assets/oscuro/titre_horizon_bits.png"><img src="assets/claro/titre_horizon_bits.png" alt="NRS^N³ · Horizon des bits. Des bits sur la frontière, et la frontière des bits." width="100%"></picture>

### Un seul seuil, d ≥ 4, relie la frontière, le bit et l'horizon

**Eduardo Nava Hernández**  
*Vérification formelle en Lean 4 · `0 sorry` · axiomes canoniques du noyau*

[![Lean 4](https://img.shields.io/badge/Lean_4-v4.34.0-blue.svg?style=flat-square)](https://leanprover.github.io/)
[![Mathlib](https://img.shields.io/badge/Mathlib-vérifié-2ea44f.svg?style=flat-square)](https://github.com/leanprover-community/mathlib4)
[![Kernel Status](https://img.shields.io/badge/Kernel-0%20sorry%20%7C%20ZFC-brightgreen.svg?style=flat-square)](Verification/Axioms.lean)

</div>

---

> ### 🏛️ Ce qui distingue le théorème et la chaîne qui relie la frontière aux bits
>
> Un seul seuil gouverne quatre objets : la dimension d ≥ 4. En dessous, la constante de cohérence vaut 1, le quantum est nul et la masse de la fibre est nulle : aucune frontière n'existe. Dès d ≥ 4, la frontière existe, le bit a l'aire de la fibre, et l'entropie de l'horizon majore l'entropie des bits.
>
> <div align="center">
> <picture><source media="(prefers-color-scheme: dark)" srcset="assets/oscuro/plaque_horizonte_master.png"><img src="assets/claro/plaque_horizonte_master.png" alt="Plaque maîtresse : la constante de cohérence C_N vaut 1 exactement en dimension 2 ou 3, la masse de la fibre vaut C_N au carré moins 1 et reste strictement positive dès d supérieur ou égal à 4 ; le bit a l'aire a au carré égale 4 ℓ_P au carré log 2 ; l'entropie des bits est majorée par l'entropie du cube, et la constante cosmologique par 3π divisé par ℓ au carré fois l'entropie des bits." width="100%"></picture>
> </div>
>
> **1 · La frontière n'existe que dès d ≥ 4.** C_N(d) = 1 exactement en d = 2 ou d = 3 ; la masse carrée de la fibre vaut C_N(d)² − 1.
>
> **2 · Le bit est la fibre.** L'aire d'un bit est a² = 4 ℓ_P² log 2, et toute coupe de frontière a une aire au moins égale à a².
>
> **3 · L'horizon majore les bits.** L'entropie du cube fermé N-dimensionnel (équivalent topologique de la boule ou sphère fermée N-dimensionnelle) majore l'entropie des bits de Bekenstein, et la limite opérationnelle d'un bit majore la constante cosmologique Λ.

---

<div align="center">
<picture><source media="(prefers-color-scheme: dark)" srcset="assets/oscuro/logo_horizon_bits.png"><img src="assets/claro/logo_horizon_bits.png" alt="Un carré parfait dont l'intérieur contient des bits : au centre un bit d'entropie log 2 ; en haut la vitesse limite c, en bas la constante de cohérence C_N, à gauche la dimension d supérieure ou égale à 4, à droite l'échelle de Planck ℓ_P ; légende : l'aire du bit égale 4 ℓ_P² log 2, aire de la fibre." width="520"></picture>
</div>

---

## ⚡ Résumé formel

Ce dépôt réunit en un seul projet `nrs3-bekenstein` (combien de bits tient une frontière), `nrs3-de-sitter` (l'horizon dont l'entropie fixe la constante cosmologique Λ) et la chaîne de masse de la fibre issue du dépôt de Yang-Mills. *Convention : l'entropie est mesurée en nats, un bit vaut log 2 ; ℓ_P est la longueur de Planck.*

* **Assemblage.** [`NRS3Horizonte/BitsFronteras.lean`](NRS3Horizonte/BitsFronteras.lean) (`frontier_iff`, `coherence_limit_iff`, `vacuum_strictly_positive_four`, `bits_on_boundary_of_rupture`, `cubeEntropy_ge_transverseEntropy`, `cubeCosmologicalConstant_le_operational`).
* **Pont vers la masse de la fibre.** [`NRS3HorizonteYM.lean`](NRS3HorizonteYM.lean) (`massSq_eq`, `massSq_zero_of_two_three`, `mass_defect_bit_chain`, `gap_and_bits`).
* **Le bit et l'aire minimale.** [`NRS3Bekenstein/OperationalLimit.lean`](NRS3Bekenstein/OperationalLimit.lean) (`operational_area_ge_single_bit`, `operational_minimal_area_eq`).
* **Aire du bit égale aire de la fibre.** [`NRS3Bekenstein/BoundaryBits.lean`](NRS3Bekenstein/BoundaryBits.lean) (`bekenstein_bit_area_eq_fiber_area`, `boundaryBitsEntropy_pos`).
* **Positivité du vide en 4 × 4 × 4.** [`NRS3DeSitter/StateCondition.lean`](NRS3DeSitter/StateCondition.lean) (`floor_lt_det_of_four_le`, `det_four`).
* **Loi d'aire sur le cube fermé N-dimensionnel (équivalent topologique de la boule ou sphère fermée N-dimensionnelle).** [`NRS3DeSitter/CubeHorizon.lean`](NRS3DeSitter/CubeHorizon.lean) (`cubeEntropy_eq_area_mul`, `cubeCosmologicalConstant_pos`).
* **Écart spectral de masse total.** [`SurgeryGapClosure.lean`](SurgeryGapClosure.lean) (`totalPhysicalGap_pos`).

---

## 📐 Démonstration constructive en 4 étapes

<div align="center">
<picture><source media="(prefers-color-scheme: dark)" srcset="assets/oscuro/plaque_horizonte_etapes.png"><img src="assets/claro/plaque_horizonte_etapes.png" alt="L'échelle déductive en quatre étapes : 1 la rupture dimensionnelle C_N(d) = 1 si et seulement si d vaut 2 ou 3 ; 2 le vide strictement positif, 0 inférieur au plancher inférieur au déterminant en 4 × 4 × 4 ; 3 le bit est la fibre, a au carré égale 4 ℓ_P au carré log 2 inférieur ou égal à l'aire de coupe ; 4 l'horizon majore les bits et la constante cosmologique." width="100%"></picture>
</div>

### Étape 1 : La rupture dimensionnelle

> **Proposition 1.1 (Constante de cohérence et masse de la fibre).** Pour d ≥ 2, C_N(d) = 1 si et seulement si d = 2 ou d = 3. La masse carrée de la fibre vaut massSq(d) = C_N(d)² − 1 ; dès d ≥ 4, 0 < massSq(4) ≤ massSq(d).

<div align="center">
<picture><source media="(prefers-color-scheme: dark)" srcset="assets/oscuro/plaque_horizonte_etape1.png"><img src="assets/claro/plaque_horizonte_etape1.png" alt="Étape 1 : la rupture dimensionnelle" width="100%"></picture>
</div>

*Module formel :* [`NRS3Horizonte/BitsFronteras.lean`](NRS3Horizonte/BitsFronteras.lean) (`coherence_limit_iff`, `frontier_iff`).  
*Module formel :* [`NRS3HorizonteYM.lean`](NRS3HorizonteYM.lean) (`massSq_eq`, `massSq_zero_of_two_three`, `mass_defect_bit_chain`).  
*Démonstration :* `coherence_limit_iff` reprend l'équivalence de la bibliothèque `NavaRobertsonIndependent` ; `massSq_eq` est la définition de la masse de la fibre.

---

### Étape 2 : Le vide strictement positif

> **Proposition 2.1 (Positivité stricte du vide).** Pour le cube 4 × 4 × 4, 0 < plancher < déterminant de Σ, avec déterminant de Σ = ((99 − 42√5) / 5)³ · plancher. Pour L > 0, σ > 0 et R > 0, l'écart spectral de masse total est strictement positif.

<div align="center">
<picture><source media="(prefers-color-scheme: dark)" srcset="assets/oscuro/plaque_horizonte_etape2.png"><img src="assets/claro/plaque_horizonte_etape2.png" alt="Étape 2 : le vide strictement positif" width="100%"></picture>
</div>

*Module formel :* [`NRS3Horizonte/BitsFronteras.lean`](NRS3Horizonte/BitsFronteras.lean) (`vacuum_strictly_positive_four`).  
*Module formel :* [`NRS3DeSitter/StateCondition.lean`](NRS3DeSitter/StateCondition.lean) (`det_four`).  
*Module formel :* [`SurgeryGapClosure.lean`](SurgeryGapClosure.lean) (`totalPhysicalGap_pos`).  
*Démonstration :* `floor_pos` donne la première inégalité et `floor_lt_det_of_four_le` la seconde dès qu'un axe a au moins quatre positions.

---

### Étape 3 : Le bit est la fibre

> **Proposition 3.1 (Aire minimale d'une coupe).** L'aire d'un bit est a² = 4 ℓ_P² log 2. Pour ℓ_P ≠ 0, dy ≥ 1, dz ≥ 1 et k ≥ 1, une coupe de dy · dz · k bits a une aire au moins égale à a² et une entropie au moins égale à log 2 ; dès d ≥ 4, le défaut de k quanta est strictement positif.

<div align="center">
<picture><source media="(prefers-color-scheme: dark)" srcset="assets/oscuro/plaque_horizonte_etape3.png"><img src="assets/claro/plaque_horizonte_etape3.png" alt="Étape 3 : le bit est la fibre" width="100%"></picture>
</div>

*Module formel :* [`NRS3Bekenstein/BoundaryBits.lean`](NRS3Bekenstein/BoundaryBits.lean) (`bekenstein_bit_area_eq_fiber_area`).  
*Module formel :* [`NRS3Bekenstein/OperationalLimit.lean`](NRS3Bekenstein/OperationalLimit.lean) (`operational_area_ge_single_bit`).  
*Module formel :* [`NRS3Horizonte/BitsFronteras.lean`](NRS3Horizonte/BitsFronteras.lean) (`single_bit_le_transverseEntropy`, `bits_on_boundary_of_rupture`).  
*Démonstration :* le nombre de bits d'une coupe vaut dy · dz · k, au moins 1 ; on le multiplie par l'aire d'un bit.

---

### Étape 4 : L'horizon majore les bits

> **Proposition 4.1 (Borne de l'horizon).** Pour M = numCross(n, c) ≥ 2, ℓ ≠ 0, dy ≥ 1, dz ≥ 1 et k ≥ 1, l'entropie des bits est majorée par l'entropie du cube fermé N-dimensionnel (équivalent topologique de la boule ou sphère fermée N-dimensionnelle), et la constante cosmologique du cube est majorée par 3π / (ℓ² · entropie des bits).

<div align="center">
<picture><source media="(prefers-color-scheme: dark)" srcset="assets/oscuro/plaque_horizonte_etape4.png"><img src="assets/claro/plaque_horizonte_etape4.png" alt="Étape 4 : l'horizon majore les bits" width="100%"></picture>
</div>

*Module formel :* [`NRS3Horizonte/BitsFronteras.lean`](NRS3Horizonte/BitsFronteras.lean) (`cubeEntropy_ge_transverseEntropy`, `cubeCosmologicalConstant_le_operational`).  
*Démonstration :* log 2 ≤ log M car M ≥ 2, puis la loi d'aire `cubeEntropy_eq_area_mul` ; la constante cosmologique décroît avec l'entropie.

---

## 📚 Catalogue des modules Lean

<details>
<summary><b>📚 Catalogue des modules Lean (8 lignes) — <i>Cliquer pour déplier</i></b></summary>
<br>

| Module | Théorème principal | Signification | `sorry` |
|:---|:---|:---|:---:|
| [`BitsFronteras.lean`](NRS3Horizonte/BitsFronteras.lean) | `bits_on_boundary_of_rupture` | Dès d ≥ 4 : défaut positif, aire au moins a², entropie au moins log 2 | `0 sorry` |
| [`NRS3HorizonteYM.lean`](NRS3HorizonteYM.lean) | `mass_defect_bit_chain` | Masse de la fibre, défaut, aire et entropie du bit dans un seul énoncé | `0 sorry` |
| [`OperationalLimit.lean`](NRS3Bekenstein/OperationalLimit.lean) | `operational_area_ge_single_bit` | Aire d'une coupe au moins égale à l'aire d'un bit | `0 sorry` |
| [`BoundaryBits.lean`](NRS3Bekenstein/BoundaryBits.lean) | `bekenstein_bit_area_eq_fiber_area` | L'aire du bit est celle de la fibre | `0 sorry` |
| [`StateCondition.lean`](NRS3DeSitter/StateCondition.lean) | `det_four` | Déterminant de Σ en 4 × 4 × 4 en fonction du plancher | `0 sorry` |
| [`CubeHorizon.lean`](NRS3DeSitter/CubeHorizon.lean) | `cubeCosmologicalConstant_pos` | Constante cosmologique du cube strictement positive | `0 sorry` |
| [`SurgeryGapClosure.lean`](SurgeryGapClosure.lean) | `totalPhysicalGap_pos` | Écart spectral de masse total strictement positif | `0 sorry` |
| [`YukawaStaggeredChain.lean`](NRS3Horizonte/YukawaStaggeredChain.lean) | `exists_eigenvalue_norm_sub_eq_yukawaMass` | Masse de Yukawa alternée (Kogut–Susskind) sur la chaîne de liaisons fortes de Physlib : écart spectral d'au moins 2 \|y v\|, exactement 2 \|y v\| si 4 divise N | `0 sorry` |

</details>

### Portée

Ce dépôt établit des inégalités, des équivalences et des positivités sur des objets discrets (cube fermé N-dimensionnel, équivalent topologique de la boule ou sphère fermée N-dimensionnelle, comptages de coupes, constante de cohérence). Il ne formalise pas un mécanisme dynamique de création des bits : il démontre le seuil d ≥ 4 et ce qui en découle pour la fibre, le bit et l'horizon.

---

## 🏛️ La mosaïque

* [`nrs3-bekenstein`](https://github.com/naype888-cloud/nrs3-bekenstein) : combien de bits tient une frontière.
* [`nrs3-de-sitter`](https://github.com/naype888-cloud/nrs3-de-sitter) : l'horizon de de Sitter et la constante cosmologique sur le cube fermé N-dimensionnel (équivalent topologique de la boule ou sphère fermée N-dimensionnelle).
* [`nava-robertson-schrodinger`](https://github.com/naype888-cloud/nava-robertson-schrodinger) : la bibliothèque `NavaRobertsonIndependent`, dont dépend ce dépôt.
* [`YM-By-Perelmans-surgery-method`](https://github.com/naype888-cloud/YM-By-Perelmans-surgery-method) : source des fichiers de la masse de la fibre.

## ⏱️ Chronologie

<details>
<summary><b>⏱️ Chronologie (3 lignes) — <i>Cliquer pour déplier</i></b></summary>
<br>

| Année | Résultat | Étape |
|:---|:---|:---|
| 2026 | Bits de frontière et aire minimale (`nrs3-bekenstein`) | Étape 3 |
| 2026 | Horizon de de Sitter et loi d'aire (`nrs3-de-sitter`) | Étape 4 |
| 2026 | Assemblage et pont vers la masse de la fibre | Étapes 1 et 2 |

</details>

## 🛠️ Compilation et certification du noyau

```bash
lake build
lake env lean Verification/Axioms.lean
lake env lean Verification/AxiomsYM.lean
```

Les fichiers [`Verification/Axioms.lean`](Verification/Axioms.lean) et [`Verification/AxiomsYM.lean`](Verification/AxiomsYM.lean) impriment les axiomes de chaque théorème : seuls `propext`, `Classical.choice` et `Quot.sound` apparaissent, aucun axiome n'est déclaré et le code ne contient aucun `sorry`. La bibliothèque `NavaRobertsonIndependent` est récupérée à la révision `354921a`, fixée dans le fichier de configuration de lake.

Provenance : `NRS3Bekenstein/`, `NRS3DeSitter/` et les fichiers de la masse de la fibre (`FibreSurgery.lean`, `FibreBand.lean`, `SpectralGap.lean`, `TreeBound.lean`, `PolymerBound.lean`, `Z2AreaLaw.lean`, `AreaBound.lean`, `AreaLawBound.lean`, `CubeAreaLaw.lean`, `SurgeryGapClosure.lean`) sont des copies sans modification ; seuls `NRS3Horizonte/BitsFronteras.lean`, `NRS3Horizonte/YukawaStaggeredChain.lean` et `NRS3HorizonteYM.lean` sont nouveaux.

## 📜 Licence

Licence NRS non commerciale 1.0.0 : voir [`LICENSE`](LICENSE).

<div align="center">

**Des bits sur la frontière, et la frontière des bits : un seul seuil, d ≥ 4.**

</div>

</div>
