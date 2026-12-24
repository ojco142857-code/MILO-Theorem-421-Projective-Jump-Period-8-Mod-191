# Teorema #421 de MILO — Ley de salto proyectivo de período $8$ en $(\mathbb{Z}/191\mathbb{Z})^2$ (`salto`)

**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia (`https://cuadradosmagicos3x3.com/`)  
**Fecha / Date:** 2026-12-23  
**Fuente oficial en MILO / Official source in MILO:** `FORMAL_N3/Codigo04_Bloque4_RaicesYFase.lean` (Sección Código #4, líneas 30–36)  
**Identificador formal / Formal identifier:** `MILO.Codigo04B4.salto`  
**Verificación / Verification:** Lean 4.36.0 + Mathlib (`EXIT_CODE_1 = 0`, `EXIT_CODE_2 = 0`, `0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente `[propext, Quot.sound]`) + SymPy 1.14.0 (`ALL_OK`).

---

## Español

### Enunciado formal

Sobre $R = \mathbb{Z}/191\mathbb{Z}$ con $\mathrm{step}(x, y) = (-7 x + 24 y,\ -24 x - 7 y)$, $\mathrm{raw}(0) = (1, 0)$, $\mathrm{raw}(n + 1) = \mathrm{step}(\mathrm{raw}(n))$ y $\mathrm{sc}(s, (x, y)) = (s x, s y)$, para todo $n \in \mathbb{N}$:

$$\mathrm{raw}(n + 8) = \mathrm{sc}\!\left(-(25 : R)^8,\ \mathrm{raw}(n)\right), \qquad -(25 : R)^8 = 55 \in \mathbb{Z}/191\mathbb{Z}.$$

### Extensión estructural certificada (Motores 1–5 y Teorema Maestro)

1. **Motor 1 (`norma_exacta_step_y_raw_421`):** identidad $7^2 + 24^2 = 25^2$ y norma exacta $(\mathrm{raw}(n))_1^2 + (\mathrm{raw}(n))_2^2 = 25^{2n}$ en $\mathbb{Z}/191\mathbb{Z}$ para todo $n \in \mathbb{N}$.
2. **Motor 2 (`linealidad_step_y_salto_iterado_421`):** homogeneidad de `step`, composición de `sc` y ley iterada $\mathrm{raw}(8 t + b) = \mathrm{sc}((-1)^t 25^{8t},\ \mathrm{raw}(b))$.
3. **Motor 3 (`doble_salto_16_y_orden_proyectivo_8_421`):** doble salto positivo $\mathrm{raw}(n + 16) = \mathrm{sc}(25^{16}, \mathrm{raw}(n))$ y minimalidad del período $8$ ($(\mathrm{raw}(k))_2 \neq 0$ para $1 \le k \le 7$).
4. **Motor 4 (`inercia_191_y_escala_no_nula_421`):** inercia de $191 \equiv 3 \pmod 4$ en $\mathbb{Z}[i]$ ($\forall x \in \mathbb{Z}/191\mathbb{Z},\ x^2 \neq -1$), $191 + 1 = 16 \cdot 12$, $-(25 : R)^8 = 55$ e inverso exacto $25 \cdot 107 = 1$.
5. **Motor 5 (`ceros_imaginarios_mod8_421`):** caracterización global exacta $(\mathrm{raw}(n))_2 = 0 \iff 8 \mid n$ para todo $n \in \mathbb{N}$.

### Delimitación honesta del alcance

Certifica incondicionalmente el Teorema `#421` (`salto`) y sus cinco motores estructurales sobre $\mathbb{Z}/191\mathbb{Z}$. No incluye las proyecciones posteriores del Código `#4`, no cierra globalmente Nivel 3 ($N_3$) ni resuelve el problema $9/9$ estrictamente positivo para $\omega(E) \ge 4$.

---

## English

### Formal statement

Over $R = \mathbb{Z}/191\mathbb{Z}$ with $\mathrm{step}(x, y) = (-7 x + 24 y,\ -24 x - 7 y)$, $\mathrm{raw}(0) = (1, 0)$, $\mathrm{raw}(n + 1) = \mathrm{step}(\mathrm{raw}(n))$, and $\mathrm{sc}(s, (x, y)) = (s x, s y)$, for all $n \in \mathbb{N}$:

$$\mathrm{raw}(n + 8) = \mathrm{sc}\!\left(-(25 : R)^8,\ \mathrm{raw}(n)\right).$$

### Certified structural extension (Engines 1–5 and Master Theorem)

1. **Engine 1 (`norma_exacta_step_y_raw_421`):** exact norm identity $(\mathrm{raw}(n))_1^2 + (\mathrm{raw}(n))_2^2 = 25^{2n}$ in $\mathbb{Z}/191\mathbb{Z}$.
2. **Engine 2 (`linealidad_step_y_salto_iterado_421`):** linearity of `step`, scaling composition, and iterated jump $\mathrm{raw}(8 t + b) = \mathrm{sc}((-1)^t 25^{8t},\ \mathrm{raw}(b))$.
3. **Engine 3 (`doble_salto_16_y_orden_proyectivo_8_421`):** double jump $\mathrm{raw}(n + 16) = \mathrm{sc}(25^{16}, \mathrm{raw}(n))$ and projective minimality of period $8$.
4. **Engine 4 (`inercia_191_y_escala_no_nula_421`):** inertia of $191$ in $\mathbb{Z}[i]$ and explicit modular inverse $25 \cdot 107 = 1$.
5. **Engine 5 (`ceros_imaginarios_mod8_421`):** global exact characterization $(\mathrm{raw}(n))_2 = 0 \iff 8 \mid n$.

### Honest scope

Unconditionally certifies Theorem `#421` (`salto`) and its five structural engines over $\mathbb{Z}/191\mathbb{Z}$. It does not globally close Level 3 ($N_3$) nor resolve the strictly positive $9/9$ magic square of squares problem for $\omega(E) \ge 4$.

---

## Archivos del paquete / Package contents (12 files)

1. `Articulo_Cientifico_Teorema_421.pdf` / `Articulo_Cientifico_Teorema_421.tex`
2. `Demostracion_Completa_Teorema_421.pdf` / `Demostracion_Completa_Teorema_421.tex`
3. `README.md`
4. `Teorema421SaltoMod191.lean`
5. `Teorema421SaltoMod191Verificado.lean`
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`
9. `lake-manifest.json`
10. `lean-toolchain`
