// From this directory on macOS: swift Brief.swift
// Typeset in memory, then replace the PDF only if the layout and text checks pass.
import AppKit
import PDFKit

let width: CGFloat = 595.28, height: CGFloat = 841.89
var box = CGRect(x: 0, y: 0, width: width, height: height)
let data = NSMutableData()
let meta = [kCGPDFContextTitle: "Card-assisted leanSPHINCS",
            kCGPDFContextSubject: "Tangem, a phone and one Ethereum account — conditional assembly in Lean"]
let ctx = CGContext(consumer: CGDataConsumer(data: data)!, mediaBox: &box, meta as CFDictionary)!
ctx.beginPDFPage(nil)
NSGraphicsContext.saveGraphicsState()
NSGraphicsContext.current = NSGraphicsContext(cgContext: ctx, flipped: false)

func color(_ rgb: Int) -> NSColor {
    NSColor(srgbRed: CGFloat(rgb >> 16) / 255, green: CGFloat((rgb >> 8) & 255) / 255,
            blue: CGFloat(rgb & 255) / 255, alpha: 1)
}
let ink = color(0x10293D), text = color(0x30495B), muted = color(0x52687A)
let teal = color(0x006D63), mint = color(0x94E4D1), rust = color(0x93411C)
let margin: CGFloat = 34, right = width - margin
func rect(_ x: CGFloat, _ y: CGFloat, _ w: CGFloat, _ h: CGFloat, _ fill: NSColor, _ r: CGFloat = 0) {
    fill.setFill()
    NSBezierPath(roundedRect: NSRect(x:x, y:height-y-h, width:w, height:h), xRadius:r, yRadius:r).fill()
}
func line(_ string: String, _ x: CGFloat, _ top: CGFloat, _ size: CGFloat, _ tint: NSColor,
          _ weight: NSFont.Weight = .regular, mono: Bool = false, end: CGFloat = right,
          tracking: CGFloat = 0, alignRight: Bool = false) {
    let font = mono ? NSFont.monospacedSystemFont(ofSize:size, weight:weight)
                    : NSFont.systemFont(ofSize:size, weight:weight)
    let run = NSAttributedString(string:string, attributes:[.font:font, .foregroundColor:tint, .kern:tracking])
    let s = run.size()
    guard s.width <= end-x+0.1 && top+s.height < height else {
        print("Overflow by \(s.width - (end-x)) pt: \(string)")
        exit(1)
    }
    run.draw(at: NSPoint(x:alignRight ? end-s.width : x, y:height-top-s.height))
}
func label(_ s: String, _ x: CGFloat, _ top: CGFloat, _ c: NSColor) {
    line(s, x, top, 8.5, c, .bold, tracking:1.05)
}
func step(_ n: String, _ y: CGFloat, _ title: String, _ a: String, _ b: String, _ eq: String) {
    line(n, margin, y+1, 11, teal, .semibold, mono:true)
    line(title, 64, y-2, 13.2, ink, .bold)
    line(a, 64, y+19, 10.6, text)
    line(b, 64, y+33, 10.6, text)
    line(eq, 64, y+52, 9.65, teal, .medium, mono:true)
}
rect(0, 0, width, height, .white)
rect(margin, 29, 4, 11, teal)
label("ETHEREUM   /   SIGNING RESEARCH", 46, 29, teal)
line("EIP-8141 DRAFT     /     22 DEC 2026", 311, 29, 8.5, muted, .semibold, tracking:0.75, alignRight:true)
line("Card-assisted leanSPHINCS", margin-1, 51, 30, ink, .bold, tracking:-0.65)
line("The proposal binds a new Ethereum account to one fixed 40-byte public key. The phone", margin, 96, 11.8, text)
line("would assemble one standard signature without reconstructing the full signing key.", margin, 112, 11.8, text)

rect(margin, 144, right-margin, 63, ink, 8)
label("TANGEM CARD", 49, 157, mint)
label("PHONE + IDEAL GATE", 217, 157, mint)
label("DRAFT VERIFIER", 400, 157, mint)
line("ECDSA over NFC", 49, 175, 11.7, .white, .semibold, end:182)
line("17 FORS openings", 217, 175, 11.7, .white, .semibold, end:365)
line("One 6,772-byte signature", 400, 175, 11.7, .white, .semibold, end:right-9)
for x: CGFloat in [184, 367] { line("→", x, 164, 16, mint, .medium) }

step("01", 228, "Prepare the phone’s share offline",
     "For each FORS leaf s, setup masks its secret X[s] with a 20-byte value derived from key k.",
     "The phone stores the masked table T, authentication paths and a cached hypertree signature.",
     "T[s] = X[s] XOR F(k, s)      F = KMAC256 bound to the account, card key and slot")
step("02", 307, "Ask the card to approve the transaction",
     "M is the 40-byte transaction signing hash, including the nonce. The chip signs a separate",
     "digest D and returns only the 64-byte response A. The ECDSA private key stays on the card.",
     "D = Keccak256(tag || chainId || sender || PK || M)      A = ECDSA.Sign(skCard, D)")
step("03", 386, "Release only the 17 selected masks",
     "An ideal WitnessPRF checks A against the card key. Using q, it selects randomizer R and",
     "one leaf per tree in one forest. Eval returns F(k, s) only for approved slots in S, or fails.",
     "(R, S) = Select(q, PK, M)     X[s] = T[s] XOR Eval(s, M, A)     for s in S")
step("04", 465, "Assemble and verify one signature",
     "The phone combines the openings with their paths and the cached hypertree signature HT.",
     "It checks the result locally. The draft verifier needs only PK, M and the signature, never A.",
     "σ = R || FORS || HT    20 + 3,740 + 3,012 = 6,772 bytes    Verify(PK, M, σ) = true")

rect(margin, 550, right-margin, 88, color(0xEAF6F2), 7)
label("WHAT LEAN PROVES", 48, 562, teal)
line("With a valid approval, matching keys and successful selection and setup, same_bytes proves", 48, 581, 10.6, ink, end:right-12)
line("that assembly matches the reference signer byte for byte. Tests checked the public key and", 48, 595, 10.6, ink, end:right-12)
line("full signature digest against leansphincs 0.2.0. The card response was synthetic.", 48, 609, 10.6, ink, end:right-12)

label("OPEN PROBLEM   /   A COMPROMISED PHONE", margin, 659, rust)
line("Tangem fixes the firmware at manufacture. Even cards that store private files cannot install", margin, 679, 10.8, text)
line("leanSPHINCS. A compromised phone could keep a reusable secret read over NFC. If it learns", margin, 694, 10.8, text)
line("the mask key k, it can compute every mask without another card approval.", margin, 709, 10.8, text)
line("A secure local WitnessPRF is still missing. The proof does not rule out one device signing alone.", margin, 733, 10.8, ink, .semibold)
line("The test prepares one forest. A full direct table needs 340 GiB before authentication paths.", margin, 748, 10.8, text)

rect(margin, 781, right-margin, 0.65, color(0xC6D5DB))
line("MODEL    PQ/Witness.lean  ·  PQ/Sphincs.lean  ·  Vectors.lean", margin, 794, 8.5, muted, .medium)
line("RESEARCH ONLY    /    1 OF 1", 410, 794, 8.5, teal, .bold, tracking:0.55, alignRight:true)
NSGraphicsContext.restoreGraphicsState()
ctx.endPDFPage()
ctx.closePDF()

let pdf = PDFDocument(data:data as Data)!
precondition(pdf.pageCount == 1)
let contents = pdf.page(at:0)!.string!
for term in ["leanSPHINCS", "same_bytes", "WitnessPRF", "340 GiB", "6,772", "ECDSA", "NFC"] {
    precondition(contents.contains(term), "Missing PDF text: \(term)")
}
let target = URL(fileURLWithPath:#filePath).deletingLastPathComponent().appendingPathComponent("Tangem-leanSPHINCS.pdf")
try (data as Data).write(to:target, options:.atomic)
print("Validated \(pdf.pageCount) page, \(data.length) bytes.")
