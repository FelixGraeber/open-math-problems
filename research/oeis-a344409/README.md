# Die beiden Vermutungen zu OEIS A344409

**Die Halbierung des Leiters verhält sich wie vermutet. Die behauptete Charakterisierung kubischer Körperdiskriminanten scheitert bei 40.500.** Die quadratische Ordnung mit Diskriminante 40.500 hat die gewöhnliche Idealklassenzahl 3. Die Ordnung mit Diskriminante 10.125 hat Klassenzahl 1. Dennoch besitzt kein kubischer Zahlkörper die Diskriminante 40.500. [Beide Originalvermutungen bei OEIS](https://oeis.org/A344409)

## 1. Diskriminante durch vier teilen

Sei Δ die Fundamentaldiskriminante eines reell-quadratischen Zahlkörpers K. Für die Ordnung O_f = ℤ + f O_K bezeichne h_f ihre gewöhnliche Picard-Klassenzahl, U_f ihre Einheitengruppe und χ(p) das Kronecker-Symbol (Δ/p). Ihre Diskriminante ist f²Δ. Die Erweiterung invertierbarer Ideale induziert eine Surjektion von Pic(O_2f) auf Pic(O_f). Insbesondere teilt h_f die Zahl h_2f. Die Klassenanzahlformel für Ordnungen liefert

    (h_2f / h_f) [U_f : U_2f] = 2            falls 2 den Leiter f teilt,
                                 2 − χ(2)     sonst.

Das ergibt sich durch Division der Formeln h_f [U_K : U_f] = h_K f ∏_{p|f} (1 − χ(p)/p). Der verwendete Klassengruppenbegriff ist der gewöhnliche ohne Vorzeichenbedingung an den reellen Stellen. [Kopp und Lagarias, Klassengruppen von Ordnungen](https://doi.org/10.2140/ent.2025.4.1)

Sei nun k ein Glied von A344409 und k modulo 16 gleich 0 oder 4. Dann ist k/4 positiv, kein Quadrat und kongruent zu 0 oder 1 modulo 4. Es ist also eine Ordnungsdiskriminante f²Δ, und h_2f = 3. Die Surjektion zeigt h_f ∈ {1, 3}. Das beweist die Behauptung für k ≡ 4 modulo 16.

Bei k ≡ 0 modulo 16 ist 4 ein Teiler von f²Δ. Also ist f gerade, oder 2 teilt Δ und χ(2) = 0. In beiden Fällen ist die rechte Seite der angezeigten Formel 2. Die positive ganze Zahl 3/h_f teilt sowohl 3 als auch 2, ist somit 1. Es folgt h_f = 3, wie behauptet.

## 2. Ein Gegenbeispiel für die kubische Äquivalenz

Wir betrachten K = ℚ(√5) mit O_K = ℤ[φ] und φ = (1+√5)/2. Dieser Ring hat Klassenzahl 1. Für den euklidischen Beweis rundet man die beiden Koordinaten in der Basis (1,φ) auf die nächsten ganzen Zahlen. Der Rest hat Koordinaten u,v mit |u|,|v| ≤ 1/2 und absoluten Normwert |u²+uv−v²| ≤ 3/4.

Die Einheiten sind genau ±φⁿ mit n ∈ ℤ. Zum direkten Nachweis genügt zu zeigen, dass zwischen 1 und φ keine Einheit liegt, denn Multiplikation mit geeigneten Potenzen von φ bringt jede positive Einheit in [1, φ). Gäbe es dort eine Einheit x mit x > 1, so wäre ihr φ-Koeffizient (x−x′)/√5 eine positive ganze Zahl. Wegen x′ = ±1/x und x+1/x < φ+1/φ = √5 wäre dieser Koeffizient gleichzeitig kleiner als 1.

Aus φ² = φ+1 folgt φⁿ = Fₙφ + Fₙ₋₁ für n ≥ 1. Eine solche Potenz liegt genau dann in O_f, wenn f den Fibonacciwert Fₙ teilt. Ihre Inverse liegt in diesem Fall ebenfalls in O_f, denn die Norm ist ±1 und Konjugation erhält die Ordnung. Die Rechnung mit aufeinanderfolgenden Fibonacci-Resten modulo 90 ergibt 90 | F₆₀ und 45 ∤ Fₙ für 1 ≤ n < 60. Also gilt für beide Leiter f = 45 und f = 90 der Einheitenindex [U_K : U_f] = 60. Der beigefügte Lean-Beweis verifiziert diese beiden Teilbarkeitsaussagen.

Für Δ = 5 gilt χ(2) = χ(3) = −1 und χ(5) = 0. Damit ergibt die Klassenanzahlformel

| Leiter f | Diskriminante 5f² | lokaler Faktor | [U_K : U_f] | h_f |
| ---: | ---: | ---: | ---: | ---: |
| 45 | 10.125 | 60 | 60 | 1 |
| 90 | 40.500 | 180 | 60 | 3 |

Sei nun L ein beliebiger kubischer Zahlkörper. Für jedes Primideal über 5 beträgt der Verzweigungsindex e höchstens 3, also ist die Verzweigung dort zahm. Der Differentenexponent ist daher e−1. Bezeichnet f hier den Restklassengrad, so folgt

    v₅(disc L) = Σ f(e−1) = 3 − Σ f ≤ 2.

Dagegen gilt 40.500 = 2² · 3⁴ · 5³. Daher kann 40.500 keine kubische Körperdiskriminante sein. Für dieses Glied k von A344409 liegt k/4 außerhalb von A344409, während k selbst außerhalb der Diskriminantenfolge A006832 liegt. Damit ist die zweite Äquivalenz widerlegt. [Conrad, The Different Ideal, §4](https://kconrad.math.uconn.edu/blurbs/gradnumthy/different.pdf) · [OEIS A006832](https://oeis.org/A006832)

## Nachrechnung und Projektstand

Der Python-Aufruf `python3 check.py` verifiziert für beide Leiter den globalen Einheitenindex und unabhängig vom Eulerprodukt die Ordnung der lokalen Einheitengruppen durch direkte Zählung der Normen modulo f. Außerdem berechnet das Programm die Zyklen reduzierter primitiver quadratischer Irrationalitäten. Die Diskriminante 10.125 liefert einen Zyklus der Länge 24, die Diskriminante 40.500 drei Zyklen der Länge 28. Die OEIS-Tabelle nennt 40.500 als Glied Nummer 1.018. [OEIS-Tabelle](https://oeis.org/A344409/b344409.txt)

Der projektunabhängige Lean-Beweis `A344409Counterexample.lean` widerlegt die kubische Äquivalenz und damit die Konjunktion der beiden OEIS-Vermutungen. Für die gewöhnliche Klassenzahl zählt er die Zyklen reduzierter primitiver quadratischer Irrationalitäten. Die Theorie der Kettenbrüche ordnet jeder zyklischen Klasse genau eine gewöhnliche Idealklasse zu. Für kubische Körper verwendet er die Parametrisierung durch irreduzible maximale binäre kubische Formen. Der Beweis zeigt direkt an den Koeffizienten, dass jede binäre kubische Form mit Diskriminante 40.500 das lokale Maximalitätskriterium bei 5 verletzt. Die beiden klassischen Identifikationen mit zahlkörpertheoretischen Begriffen stehen in den Quellen. [Kaneko und Mori, §1](https://catalog.lib.kyushu-u.ac.jp/opac_download_md/20485/026.pdf) · [Bhargava, Shankar und Tsimerman, Sätze 9 und 14](https://www.math.toronto.edu/~ila/BST.pdf)

Der gepinnte Projektchecker hat die neue vollständige Formulierung und die zugehörige Widerlegung im lokalen Prüflauf akzeptiert. Sein Axiomenbericht nennt propext, Classical.choice und Quot.sound. Die Verzeichnisse `statements/` und `proofs/` enthalten die beiden Dateien für das Projekt. Der frühere Statement-PR formuliert ausschließlich die erste OEIS-Vermutung. Die beiden Ansätze haben daher unterschiedliche Ziele. Ob das Projekt die hier vorgeschlagene Übersetzung übernimmt, entscheidet dessen menschliches Review. `Arithmetic.lean` verifiziert zusätzlich die Fibonacci-Rechnung des Papierbeweises. [Früherer Statement-PR](https://github.com/lefttosolve2/open-math-agents/pull/122829)
